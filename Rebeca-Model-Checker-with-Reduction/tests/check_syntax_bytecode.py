"""Extract projection methods and resolve the dimensions callback before normalization."""
import re
import subprocess
import sys
from pathlib import Path


def check_projection(text):
    """Regression guard on getter order only. Does not verify JVM data flow."""
    marker = "private static com.google.gson.JsonArray projectSyntax("
    if text.count(marker) != 1:
        raise ValueError("ambiguous projectSyntax")
    body = text.split(marker)[1].split("\n\n", 1)[0]
    actual = re.findall(r"invokevirtual[^\n]*objectmodel/([\w]+\.get\w+):", body)
    expected = """
    BlockStatement.getStatements
    ConditionalStatement.getCondition ConditionalStatement.getStatement ConditionalStatement.getElseStatement
    WhileStatement.getCondition WhileStatement.getStatement
    FieldDeclaration.getVariableDeclarators VariableDeclarator.getVariableInitializer
    VariableDeclarator.getVariableName OrdinaryVariableInitializer.getValue FieldDeclaration.getType
    BinaryExpression.getOperator BinaryExpression.getLeft BinaryExpression.getRight
    UnaryExpression.getOperator UnaryExpression.getExpression
    PlusSubExpression.getOperator PlusSubExpression.getValue
    CastExpression.getType CastExpression.getExpression NonDetExpression.getChoices
    DotPrimary.getLeft DotPrimary.getRight Literal.getType Literal.getLiteralValue
    TermPrimary.getParentSuffixPrimary ParentSuffixPrimary.getArguments
    TimedRebecaParentSuffixPrimary.getAfterExpression TimedRebecaParentSuffixPrimary.getDeadlineExpression
    TermPrimary.getName TermPrimary.getLabel TermPrimary.getLabel Label.getName
    TermPrimary.getType TermPrimary.getIndices
    """.split()
    if actual != expected:
        raise ValueError(f"projectSyntax getter sequence changed: {actual}")


def check_dimensions(text, verbose):
    marker = "private static com.google.gson.JsonArray projectType("
    body = text.split(marker)[1].split("\n\n", 1)[0]
    targets = re.findall(r"// InvokeDynamic #(\d+):accept:\(Lcom/google/gson/JsonArray;\)Ljava/util/function/Consumer;", body)
    if len(targets) != 1:
        raise ValueError("ambiguous dimension callback")
    table = verbose.partition("\nBootstrapMethods:\n")[2]
    pattern = (rf"^  {targets[0]}: #\d+ REF_invokeStatic java/lang/invoke/LambdaMetafactory\.metafactory:[^\n]+\n"
               r"    Method arguments:\n"
               r"      #\d+ \(Ljava/lang/Object;\)V\n"
               r"      #\d+ REF_invokeVirtual com/google/gson/JsonArray\.add:\(Ljava/lang/Number;\)V\n"
               r"      #\d+ \(Ljava/lang/Integer;\)V$")
    if len(re.findall(pattern, table, re.MULTILINE)) != 1:
        raise ValueError("projectType must append dimensions as numbers in encounter order")


def extract(directory):
    text = subprocess.check_output(
        ["javap", "-p", "-c", "-classpath", str(directory), "HandlerAstAudit"], text=True)
    check_projection(text)
    verbose = subprocess.check_output(
        ["javap", "-p", "-v", "-classpath", str(directory), "HandlerAstAudit"], text=True)
    check_dimensions(text, verbose)
    for name in ("syntaxList", "node", "projectSyntax", "projectType"):
        save_method(text, directory, name)


def save_method(text, directory, name):
    marker = f"private static com.google.gson.JsonArray {name}("
    if text.count(marker) != 1:
        raise ValueError(f"ambiguous {name}")
    body = text.split(marker)[1].split("\n\n", 1)[0].split("Code:\n", 1)[1]
    # Keep resolved descriptors, offsets, targets and argument counts.
    lines = [" ".join(re.sub(r"#\d+", "#", line).split()) for line in body.splitlines()]
    (directory / f"{name}.jvm").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    extract(Path(sys.argv[1]).resolve())
