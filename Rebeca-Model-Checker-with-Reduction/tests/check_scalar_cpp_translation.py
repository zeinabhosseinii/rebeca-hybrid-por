#!/usr/bin/env python3
"""Check the scalar handler and field layout emitted by the atomic FTTS generator."""

import argparse
import json
from pathlib import Path
import re
from typing import NamedTuple


TOKEN = re.compile(r'\s+|//[^\n]*|/\*[\s\S]*?\*/|"(?:[^"\\]|\\.)*"|[A-Za-z_]\w*|\d+|==|\+\+|[^\s]')


def tokens(text):
    return [t for t in TOKEN.findall(text) if not t[0].isspace() and not t.startswith(("//", "/*"))]


def method(source, name):
    """Extract one definition, retaining braces and strings as distinct tokens."""
    items = tokens(source)
    prefix = tokens(name) + ["("]
    matches = [i + len(prefix) for i in range(len(items)) if items[i:i + len(prefix)] == prefix]
    if len(matches) != 1:
        raise ValueError(f"Expected one definition of {name}")
    start = matches[0]
    end = items.index(")", start)
    if items[end + 1] != "{":
        raise ValueError(f"Missing function body for {name}")
    depth = 1
    for i in range(end + 2, len(items)):
        depth += (items[i] == "{") - (items[i] == "}")
        if depth == 0:
            return items[start:end], items[end + 2:i]
    raise ValueError(f"Unbalanced function body for {name}")


def normalized(node):
    tag, *parts = node
    if tag == "seq":
        return normalized(parts[0]) + normalized(parts[1])
    if tag == "skip":
        return []
    if tag == "branch":
        test, yes, no = parts
        return [["branch", test, normalized(yes), normalized(no)]]
    return [node]


class ScalarCpp:
    def __init__(self, items, fields, parameters):
        self.items = items
        self.position = 0
        self.reference = {f"_ref_{name}": ["field", i] for i, name in enumerate(fields)}
        self.reference.update({f"_ref_{name}": ["parameter", i] for i, name in enumerate(parameters)})
        self.choices = []

    def next(self):
        return self.items[self.position] if self.position < len(self.items) else None

    def take(self):
        value = self.next()
        if value is None:
            raise ValueError("Unexpected end of scalar C++")
        self.position += 1
        return value

    def expect(self, *expected):
        actual = [self.take() for _ in expected]
        if actual != list(expected):
            raise ValueError(f"Expected {expected!r}, found {actual!r}")

    def literal(self):
        token = self.take()
        if token in ("true", "false"):
            return int(token == "true"), "boolean"
        sign = -1 if token == "-" else 1
        word = self.take() if sign == -1 else token
        if not re.fullmatch(r"0|[1-9][0-9]*", word):
            raise ValueError(f"Not a decimal integer literal: {word}")
        value = sign * int(word)
        if not -2147483648 <= value < 2147483648:
            raise ValueError("Literal outside the signed 32-bit fragment")
        return value, "int"

    def choice(self):
        site = len(self.choices)
        self.expect(f"nonDetUsed{site}", "=", "true", ",", "static_cast", "<")
        kind = self.take()
        bounds = {"byte": (-128, 128), "short": (-32768, 32768),
                  "int": (-2147483648, 2147483648), "boolean": (0, 2)}
        if kind not in bounds:
            raise ValueError(f"Unsupported choice cast: {kind}")
        self.expect(">", "(")
        values = []
        while self.next() != "(":
            self.expect(f"nonDetIndex{site}", "==", str(len(values)), "?", "(")
            values.append(self.literal())
            self.expect(")", ":")
        self.expect("(")
        values.append(self.literal())
        self.expect(")", ")", ")")
        lo, hi = bounds[kind]
        if any(not lo <= value < hi or (kind == "boolean") != (typ == "boolean")
               for value, typ in values):
            raise ValueError(f"Choice cast changes the source value: {kind}")
        self.choices.append(len(values))
        return ["castChoice", kind, values]

    def expression(self):
        token = self.next()
        if token == "ariaCheckedIntAdd":
            self.expect("ariaCheckedIntAdd", "(", "{")
            left = self.expression()
            self.expect(",")
            right = self.expression()
            self.expect("}", ")")
            return ["add", left, right]
        if token == "(":
            self.take()
            if self.next() == f"nonDetUsed{len(self.choices)}":
                return self.choice()
            left = self.expression()
            op = self.take()
            names = {"==": "equal", "<": "less", "=": "assign"}
            if op not in names:
                raise ValueError(f"Unsupported C++ operator: {op}")
            right = self.expression()
            self.expect(")")
            if op == "=":
                if left[0] != "field":
                    raise ValueError("Assignment must target a field")
                return ["assign", left[1], right]
            return [names[op], left, right]
        if token in self.reference:
            return self.reference[self.take()]
        return ["literal", self.literal()]

    def block(self):
        self.expect("{")
        result = []
        while self.next() != "}":
            if self.next() == "{":
                result.append(self.block())
            elif self.next() == "if":
                self.expect("if", "(")
                test = self.expression()
                self.expect(")")
                yes = self.block()
                if self.next() == "else":
                    self.take()
                    result.append(["ifElse", test, yes, self.block()])
                else:
                    result.append(["ifOnly", test, yes])
            elif self.next() == "assertion":
                self.expect("assertion", "(")
                result.append(["assert", self.expression()])
                self.expect(")", ";")
            else:
                assignment = self.expression()
                if assignment[0] != "assign":
                    raise ValueError("Unsupported standalone C++ expression")
                result.append(assignment)
                self.expect(";")
        self.expect("}")
        return ["block", result]


def same_tokens(observed, expected, what):
    wanted = tokens(expected)
    if observed != wanted:
        index = next((i for i, (a, b) in enumerate(zip(observed, wanted)) if a != b),
                     min(len(observed), len(wanted)))
        raise ValueError(f"{what} differs at token {index}: {observed[index:index+5]!r} "
                         f"vs {wanted[index:index+5]!r}")


def verify_handler(source, actor, handler, ast):
    args, body = method(source, f"{actor}Actor::msgsrv{handler}")
    same_tokens(args, ", ".join(f"int _ref_{p}" for p in ast["parameters"]), "parameters")
    # These are the standard monitor declarations and optional diagnostic
    # names, before the scalar handler and its generated choice tail.
    prefix = tokens(f'''long arrayIndexChecker = 0; shift = 1;
        #ifdef SAFE_MODE
        string reactiveClassName = this->getName();
        string methodName = "{handler}";
        #endif''')
    if body[:len(prefix)] != prefix:
        raise ValueError("Unexpected scalar handler prologue")
    parser = ScalarCpp(body[len(prefix):], ast["fields"], ast["parameters"])
    declared = 0
    while parser.next() == "static":
        parser.expect(*tokens(f"static int nonDetIndex{declared} = 0;"
                              f"bool nonDetUsed{declared} = false;"))
        declared += 1
    parser.expect("#", "ifdef", "TTS", "#", "endif")
    emitted = parser.block()
    if normalized(lower_cpp(emitted)) != normalized(ast["body"]):
        raise ValueError(f"Native handler differs from typed AST: {emitted!r}")
    if declared != len(parser.choices):
        raise ValueError("Mismatch between declared and used choice sites")
    parser.expect(f"_RETURN_POINT_{handler.upper()}", ":")
    for site, count in reversed(list(enumerate(parser.choices))):
        parser.expect(*tokens(f"if (nonDetUsed{site}) {{"
                              f"if (++nonDetIndex{site} < {count}) return 1;"
                              f"nonDetIndex{site} = 0; }}"))
    parser.expect("return", "0", ";")
    if parser.next() is not None:
        raise ValueError("Unexpected trailing handler code")
    return parser.choices, emitted


def verify_layout(source, actor, fields):
    prefix = f"{actor}Actor::"
    _, save_fields = method(source, prefix + "marshalVariablesToArray")
    _, read_fields = method(source, prefix + "unmarshalVariablesFromArray")
    same_tokens(save_fields, "int marshalIndex = 0;" + "".join(
        f"memcpy(&array[marshalIndex], &_ref_{name}, (1 * INT_SIZE));"
        "marshalIndex += (1 * INT_SIZE);" for name in fields), "field save")
    same_tokens(read_fields, "int index = 0;" + "".join(
        f"memcpy(&_ref_{name}, &array[index], (1 * INT_SIZE));"
        "index += (1 * INT_SIZE);" for name in fields), "field restore")
    _, save = method(source, prefix + "marshalActorToArray")
    _, restore = method(source, prefix + "unmarshalActorFromArray")
    same_tokens(save, """
        int i,j, marshalIndex = 0;
        for (i = (shift ? 1 : 0); i < maxQueueLength; i++)
            {writeMessageId(array + marshalIndex, messageQueue[i]); marshalIndex += MessageIdBytes;}
        if (shift) {writeMessageId(array + marshalIndex, 0); marshalIndex += MessageIdBytes;}
        for (i = (shift ? 1 : 0); i < maxQueueLength; i++)
            {writeActorId(array + marshalIndex, senderQueue[i]); marshalIndex += ActorIdBytes;}
        if (shift) {writeActorId(array + marshalIndex, 0); marshalIndex += ActorIdBytes;}
        if (maxParamLength != 0) {
            for (i = (shift ? 1 : 0); i < maxQueueLength; i++) {
                for (j = 0; j < maxParamLength; j++) {array[marshalIndex++] = paramQueue[i][j];}
            }
            if (shift) {for (j = 0; j < maxParamLength; j++) {array[marshalIndex++] = 0;}}
        }
        #ifdef NO_ATOMIC_EXECUTION
        memcpy(&array[marshalIndex], &__pc, 4); marshalIndex += 4;
        #endif
        marshalVariablesToArray(&array[marshalIndex]);
    """, "queue save")
    same_tokens(restore, """
        int index = 0, i, j;
        shift = 0;
        for (i = 0; i < maxQueueLength; i++) {
            messageQueue[i] = readMessageId(array + index); index += MessageIdBytes;
        }
        for (i = 0; i < maxQueueLength; i++) {senderQueue[i] = readActorId(array + index); index += ActorIdBytes;}
        if (maxParamLength != 0) {
            for (i = 0; i < maxQueueLength; i++) {
                for (j = 0; j < maxParamLength; j++) {paramQueue[i][j] = array[index++];}
            }
        }
        #ifdef NO_ATOMIC_EXECUTION
        memcpy(&__pc, &array[index], 4); index += 4;
        #endif
        unmarshalVariablesFromArray(&array[index]);
    """, "queue restore")


def verify_parameters(source, actor, handler, parameters):
    prefix = f"{actor}Actor::"
    _, selector = method(source, prefix + "methodSelectorAndExecutor")
    start = tokens("switch (messageQueue[0]) {")
    end = tokens("} return -1;")
    if selector[:len(start)] != start or selector[-len(end):] != end:
        raise ValueError("Unexpected dispatch around the message selector")
    label = tokens(f"case {handler.upper()}:")
    entries = [i + len(label) for i in range(len(selector)) if selector[i:i + len(label)] == label]
    if len(entries) != 1:
        raise ValueError("Missing or repeated handler ID in the selector")
    start = entries[0]
    end = selector.index("}", start) + 1
    passed = ", ".join(f"_ref_{p}" for p in parameters)
    reads = ""
    direct = tokens(f"{{return msgsrv{handler}(readMessageInt(paramQueue[0]));}}")
    if len(parameters) == 1 and selector[start:end] == direct:
        passed = "readMessageInt(paramQueue[0])"
    elif parameters:
        reads = "int i = 0;" + "".join(
            f"int _ref_{p}; memcpy(&_ref_{p}, &paramQueue[0][i], (1 * INT_SIZE));"
            "i += (1 * INT_SIZE);" for p in parameters)
    same_tokens(selector[start:end], f"{{{reads} return msgsrv{handler}({passed});}}", "parameter read")
    args, enqueue = method(source, prefix + f"_msg_{handler}")
    signature = ["byte senderId"] + [f"int _ref_{p}" for p in parameters]
    same_tokens(args, ", ".join(signature), "enqueue parameters")
    writes = "".join(
        f"memcpy(&paramsValues[index], &_ref_{p}, (1 * INT_SIZE)); index += (1 * INT_SIZE);"
        for p in parameters)
    same_tokens(enqueue, f"""
        queueTail = 0;
        enqueueMessage({handler.upper()}, senderId);
        if (maxParamLength != 0) {{
            int index = 0;
            byte paramsValues[maxParamLength];
            memset(paramsValues, 0, maxParamLength);
            {writes}
            enqueue(paramQueue, paramsValues, maxParamLength);
        }}
    """, "parameter write")


def verify_promotion(source):
    _, observed = method(source, "AbstractTimedRebecaAnalyzer::changeOrder")
    swaps = "".join(
        f"typedSwap(rebecs[rebecId]->{column}[shiftQueue], "
        f"rebecs[rebecId]->{column}[shiftQueue - 1], {kind})"
        for column, kind in (("executionTime", "TIME_TYPE"), ("deadline", "TIME_TYPE"),
                             ("messageQueue", "MessageId"), ("senderQueue", "ActorId"), ("paramQueue", "byte*")))
    same_tokens(observed, "for (int shiftQueue = alternativesCounter; shiftQueue > 0; shiftQueue--) {"
                + swaps + "}", "message promotion")


class CheckedHandler(NamedTuple):
    choices: list[int]
    body: list
    source: str


def verify_checked_int_add(directory):
    source = (directory / "Types.h").read_text()
    parameters, body = method(source, "constexpr int ariaCheckedIntAdd")
    same_tokens(parameters, "AriaIntAddOperands operands", "checked int addition operands")
    same_tokens(body, """
        return ariaNarrowInt(static_cast<std::int64_t>(operands.left) + operands.right,
                             "Signed 32-bit integer addition overflow");
    """, "checked int addition")
    _, narrow = method(source, "constexpr int ariaNarrowInt")
    same_tokens(narrow, """
        return value < std::numeric_limits<int>::min() || value > std::numeric_limits<int>::max()
            ? throw IntOverflowException(message) : static_cast<int>(value);
    """, "checked int narrowing")


def verify(directory, actor, handler, ast):
    source = (directory / f"{actor}Actor.cpp").read_bytes().decode("utf-8")
    choices, emitted = verify_handler(source, actor, handler, ast)
    verify_checked_int_add(directory)
    verify_layout(source, actor, ast["fields"])
    verify_parameters(source, actor, handler, ast["parameters"])
    verify_promotion((directory / "AbstractTimedRebecaAnalyzer.cpp").read_text())
    _, direct_read = method((directory / "AbstractActor.cpp").read_text(), "AbstractActor::readMessageInt")
    same_tokens(direct_read, "int value; memcpy(&value, payload, sizeof(value)); return value;",
                "single-int copy")
    return CheckedHandler(choices, emitted, source)


def ast_term(node):
    """Render only known constructors and integer data into Lean syntax."""
    tag, *children = node
    match tag, children:
        case ("literal" | "field" | "parameter"), [value] if type(value) is int:
            return f"(AriaScalarAst.Expr.{tag} ({value}))"
        case "choice", [values] if values and all(type(value) is int for value in values):
            return f"(AriaScalarAst.Expr.choice {values})"
        case ("add" | "equal" | "less"), [left, right]:
            return f"(AriaScalarAst.Expr.{tag} {ast_term(left)} {ast_term(right)})"
        case "assign", [index, value] if type(index) is int:
            return f"(AriaScalarAst.Body.assign {index} {ast_term(value)})"
        case ("seq" | "branch" | "assert"), _ if len(children) == {"seq": 2, "branch": 3, "assert": 1}[tag]:
            return f"(AriaScalarAst.Body.{tag} {' '.join(map(ast_term, children))})"
        case "skip", []:
            return "AriaScalarAst.Body.skip"
        case _:
            raise ValueError(f"Unknown normalized AST node: {node!r}")


def lower_cpp(node):
    """Project the C++ syntax onto the reference AST for the fast check."""
    tag, *parts = node
    if tag == "literal":
        return ["literal", parts[0][0]]
    if tag == "castChoice":
        return ["choice", [value for value, _ in parts[1]]]
    if tag == "block":
        result = ["skip"]
        for stmt in reversed(parts[0]):
            result = ["seq", lower_cpp(stmt), result]
        return result
    if tag in {"ifOnly", "ifElse"}:
        true_branch = lower_cpp(parts[1])
        false_branch = lower_cpp(parts[2]) if tag == "ifElse" else ["skip"]
        return ["branch", lower_cpp(parts[0]), true_branch, false_branch]
    return [tag, *(lower_cpp(part) if isinstance(part, list) else part for part in parts)]


def cpp_term(node):
    tag, *parts = node
    if tag == "literal":
        return f"(.literal {literal_term(parts[0])})"
    if tag == "castChoice":
        kind, values = parts
        options = ", ".join(map(literal_term, values))
        return f"(.choice .{kind} [{options}])"
    if tag == "block":
        body = ".empty"
        for stmt in reversed(parts[0]):
            body = f"(.seq {cpp_term(stmt)} {body})"
        return f"(.block {body})"
    if tag in {"add", "equal", "less"}:
        return f"(.binary .{tag} {cpp_term(parts[0])} {cpp_term(parts[1])})"
    return f"(.{tag} {' '.join(cpp_term(p) if isinstance(p, list) else str(p) for p in parts)})"


def literal_term(literal):
    value, kind = literal
    if kind == "boolean":
        return f"(.boolean {'true' if value else 'false'})"
    return f"(.integer ({value}))"


def write_certificate(path, module, ast, actor, handler, emitted, *, rebeca=None):
    if rebeca is not None:
        module = module.replace("ScalarCppText", "ScalarRebecaSource")
    lines = [f"import {module}", "", "namespace ScalarTranslationExecution", "",
             "open AriaScalarAst AriaScalarCppText", "",
             f"def typedSource : Body := {ast_term(ast['body'])}",
             f"def names : Names := ⟨{json.dumps(ast['fields'])}, {json.dumps(ast['parameters'])}⟩"]
    if rebeca is not None:
        rebeca_input = path.with_name(f"{path.stem}.rebeca")
        rebeca_input.write_bytes(rebeca.read_bytes())
        lines.extend(["", f"def rebecaSource : String := include_str {json.dumps(rebeca_input.name)}"])
    for mode, artifact in emitted.items():
        name = f"emitted_{mode}"
        raw = f"raw_{mode}"
        raw_path = path.with_name(f"{path.stem}-{mode}.cpp")
        raw_path.write_bytes(artifact.source.encode("utf-8"))
        checked = f"{mode}_translation_checked"
        source_checked = f"{mode}_text_checked"
        identity = f"{json.dumps(actor)} {json.dumps(handler)} names"
        lines.extend(["", f"def {raw} : String := include_str {json.dumps(raw_path.name)}",
                      f"def {name} : Statement := {cpp_term(artifact.body)}", "",
                      f"theorem {source_checked} : matchesSource {raw} {identity} {name} = true := by",
                      "  native_decide", "",
                      f"theorem {checked} : check {raw} {identity} typedSource {name} = true := by",
                      f"  unfold check; rw [{source_checked}]; decide", "",
                      f"theorem {mode}_same_run (args : Arguments) (fields : Store) :",
                      f"    run args typedSource fields = run args {name}.lower fields :=",
                      f"  accepted_same_run {checked} args fields"])
        if rebeca is not None:
            checked_source = f"{mode}_source_checked"
            lines.extend(["", f"theorem {checked_source} : AriaScalarRebecaSource.check",
                          f"    rebecaSource {raw} {identity} typedSource {name} = true := by",
                          "  native_decide", "",
                          f"theorem {mode}_source_run (args : Arguments) (fields : Store) :",
                          "    ∃ parsed, AriaScalarRebecaSource.parseHandler rebecaSource",
                          f"      {json.dumps(actor)} {json.dumps(handler)} = some (names, parsed) ∧",
                          f"      run args parsed fields = run args {name}.lower fields :=",
                          f"  AriaScalarRebecaSource.accepted_source_run {checked_source} args fields"])
    lines.extend(["", "end ScalarTranslationExecution", ""])
    path.write_text("\n".join(lines))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with uninstrumented generated C++")
    parser.add_argument("ast", type=Path, help="HandlerAstAudit JSON for the same handler")
    parser.add_argument("actor")
    parser.add_argument("handler")
    parser.add_argument("--certificate", type=Path, help="write the Lean certificate to this file")
    parser.add_argument("--rebeca", type=Path, help="include the original Rebeca text in the certificate")
    parser.add_argument("--module", choices=("ScalarCppText", "AriaProofs.ScalarCppText"),
                        default="ScalarCppText")
    args = parser.parse_args()
    ast = json.loads(args.ast.read_text())
    result = verify(args.directory, args.actor, args.handler, ast)
    if args.certificate:
        write_certificate(args.certificate, args.module, ast, args.actor, args.handler, {"native": result},
                          rebeca=args.rebeca)
    print(f"{args.actor}.{args.handler}: handler, carry and snapshot layout match, choices {result.choices}")


if __name__ == "__main__":
    main()
