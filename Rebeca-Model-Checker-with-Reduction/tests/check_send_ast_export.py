#!/usr/bin/env python3
"""Check the Java send export against actual Timed C++ using Lean.

Run with LEAN_PATH pointing at the compiled dependencies of NativeEmptyStorage.
The fixture describes argument declarations only, including the declared array
extent. It does not validate the representation of the live array contents.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from check_native_initial_deadlock import run_send_obligations

ROOT = Path(__file__).resolve().parent


def quote(value):
    if not value.isascii():
        raise ValueError("fixture expects ASCII")
    return json.dumps(value)


def lean_arg(node):
    match node:
        case ["literal", value]:
            return f".literal {value}"
        case ["increment", name]:
            return f".increment {quote(name)}"
        case ["read", name, line, offset]:
            return f".read {quote(name)} {line} ({lean_arg(offset)})"
        case _:
            raise ValueError(f"unsupported AST node: {node!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--jar", required=True, type=Path)
    options = parser.parse_args()
    out = options.output.resolve()
    jar = options.jar.resolve()
    out.mkdir()
    run_send_obligations(out, jar)
    probe = out / "send-obligations"
    classes = out / "classes"
    classes.mkdir()
    subprocess.run(["javac", "--release", "17", "-cp", str(jar), "-d", str(classes),
                    str(ROOT / "HandlerAstAudit.java")], check=True)
    exported = out / "start.json"
    subprocess.run(["java", "-cp", os.pathsep.join(map(str, (classes, jar))),
                    "HandlerAstAudit", str(probe / "Probe.rebeca"), "Probe", "start",
                    str(exported), "--sends"], check=True)
    ast = json.loads(exported.read_text())
    source = (probe / "ProbeActor.cpp").read_text()
    handler_definition = source.split("ProbeActor::msgsrvstart (", 1)[1]
    cpp_signature, body = handler_definition.split(")", 1)
    body = body.split("_RETURN_POINT_START:", 1)[0]
    parameters = [name for kind, name in ast["parameters"] if kind == "int"]
    if parameters != ["unusedFirst", "unusedSecond"] or len(parameters) != len(ast["parameters"]):
        raise ValueError("unexpected typed handler signature")
    spans = re.findall(
        r"((?:auto __aria_send_arg_0 = .*?)?)(auto __aria_send_after = .*?)"
        r"return __aria_send_receiver->_timed_msg_(\w+)\(", body)
    if len(spans) != len(ast["sends"]) or len(spans) != 2:
        raise ValueError("C++ send count disagrees with Java AST fixture")
    lines = ["open AriaResolvedSend", "set_option maxRecDepth 4096",
             "def extractedBindings : String → Option Binding"]
    for kind, name, value in ast["bindings"]:
        if kind == "intSlot":
            binding = f".intSlot {value}"
        elif kind == "intArray":
            binding = f".intArray (List.replicate {value} 0)"
        else:
            raise ValueError(f"unknown binding kind: {kind}")
        lines.append(f"  | {quote(name)} => some ({binding})")
    lines.append("  | _ => none")
    max_time = int(re.search(r"^#define MAX_TIME (0x[0-9a-fA-F]+|[0-9]+)\s*$",
                             (probe / "Config.h").read_text(), re.MULTILINE)[1], 0)
    projected = []
    exported_sends = []
    certificates = []
    actions = []
    wire_entries = []
    wire_calls = []
    receiver_lines = ast["receiverLines"]
    if len(receiver_lines) != len(spans):
        raise ValueError("C++ send count disagrees with Java receiver locations")
    for index, ((declarations, timing_cpp, target), (tag, name, args, after, deadline)) in enumerate(
            zip(spans, ast["sends"], strict=True)):
        after_term = "none" if after is None else f"some ({after})"
        deadline_term = "none" if deadline is None else f"some ({deadline})"
        if tag != "send" or name != target:
            raise ValueError("C++ message server disagrees with Java AST")
        arguments = "[" + ", ".join(map(lean_arg, args)) + "]"
        projected.append(f".selfSend {quote(name)} {arguments}")
        wire_entries.append(f"⟨({projected[-1]}), ⟨{after_term}, {deadline_term}⟩⟩")
        wire_calls.append(f"⟨{quote(target)}, {quote(declarations)}, {quote(timing_cpp)}⟩")
        exported_sends.append(f"⟨{quote(name)}, {arguments}⟩")
        lines.append(
            f"theorem checked{index} : checkSource extractedBindings {arguments} "
            f"{quote(declarations)} = true := by decide")
        certificates.append(f"cert{index}")
        lines.extend([
            f"def cert{index} : AriaCertifiedSendHandler.Certificate extractedBindings where",
            f"  send := ⟨{quote(name)}, {arguments}⟩",
            f"  declarations := {quote(declarations)}",
            f"  args := (({arguments} : List SourceArg).mapM (resolve extractedBindings)).getD []",
            "  resolved := by rfl",
            f"  accepted := checked{index}",
        ])
        lines.extend([
            f"def timed{index} : AriaFttsTimingCertificate.CheckedAction extractedBindings where",
            f"  cert := cert{index}",
            f"  timing := ⟨{after_term}, {deadline_term}⟩",
            f"  cppTiming := {quote(timing_cpp)}",
            "  checked := by decide",
            f"#check AriaFttsTimingCertificate.checked_timing_exact timed{index}",
        ])
        actions.append(f"timed{index}.action 0 {max_time} 0 1 0")
        lines.append(
            f"#check AriaIntSendBytes.checked_int_send_exact extractedBindings "
            f"{arguments} {quote(declarations)} checked{index}")
    lines.extend([
        "open AriaSendHandlerCertificate",
        f"def projectedHandler : List AstStatement := [{', '.join(projected)}]",
        f"def exportedHandler : List Send := [{', '.join(exported_sends)}]",
        "theorem exportedExact : extract projectedHandler = some exportedHandler := by rfl",
        "example : Extracts projectedHandler exportedHandler := "
        "(extraction_exact _ _).mp exportedExact",
        f"def certificates := [{', '.join(certificates)}]",
        "theorem certificatesCover : extract projectedHandler = "
        "some (certificates.map AriaCertifiedSendHandler.Certificate.send) := by rfl",
        "#check AriaCertifiedSendHandler.certified_handler_exact "
        "projectedHandler certificates certificatesCover",
        "#check AriaConcreteSendHandler.concrete_handler_exact "
        "projectedHandler certificates certificatesCover",
        "example : extract (projectedHandler ++ [.unsupported]) = none := by rfl",
        "open AriaCertifiedFttsHandler",
        f"def fttsActions : List (Action extractedBindings) := [{', '.join(actions)}]",
        "def initialFtts : AriaCertifiedFttsHandler.State := ⟨fun _ => 0, ⟨[], by simp [AriaFttsHandlerQueue.Ordered]⟩⟩",
        "#check certified_ftts_handler_exact projectedHandler fttsActions certificatesCover",
        "#check AriaFttsTimingCertificate.timed_handler_exact projectedHandler "
        f"[timed0, timed1] 0 {max_time} 0 1 0",
        "example : (match execute AriaCheckedSendExpression.emitted nativeBytes "
        "insertNative 2 initialFtts fttsActions with "
        "| [.overflow s] => s.pending.val.length == 1 && s.store 0 == 2 | _ => false) = true := by decide",
        "example : (match execute AriaCheckedSendExpression.emitted nativeBytes "
        "insertNative 3 initialFtts fttsActions with "
        "| [.complete s] => s.pending.val.length == 2 && s.store 0 == 2 | _ => false) = true := by decide",

    ])
    lines.extend([
        "#check AriaFttsTimingCertificate.CheckedRun.handler_exact [timed0, timed1]",
        "example : AriaFttsTimingCertificate.checkedTimes ⟨some 2147483647, none⟩ "
        "1 2147483647 = none := by decide",
        "example : AriaFttsTimingCertificate.checkedTimes ⟨none, some 2147483647⟩ "
        "1 2147483647 = none := by decide",
    ])
    lines.extend([
        "open AriaVerifiedSendExport",
        f"def wireEntries : List Entry := [{', '.join(wire_entries)}]",
        f"def wireCalls : List Emitted := [{', '.join(wire_calls)}]",
        "def built := certify extractedBindings wireEntries wireCalls",
        "def wholeCertificate := built.get (by decide)",
        "theorem generatedCertificate : built = some wholeCertificate := by rfl",
        "#check certified_export_handler_exact generatedCertificate",
        "example : (certify extractedBindings wireEntries (wireCalls.drop 1)).isSome = false := by decide",
        "example : (certify extractedBindings wireEntries "
        "(wireCalls.map fun call => { call with target := \"invalid\" })).isSome = false := by decide",
    ])
    field_terms = []
    next_slot = 0
    for kind, name, value in ast["bindings"]:
        if kind == "intSlot" and value == next_slot:
            field_terms.append(f".scalar {quote(name)}")
            next_slot += 1
        elif kind == "intArray":
            field_terms.append(f".array {quote(name)} {value}")
        else:
            raise ValueError("noncanonical AST field slot")
    lines.extend([
        "open AriaSendSourceAudit",
        f"def sourceFields : List Field := [{', '.join(field_terms)}]",
        f"def sourceParameters : List String := [{', '.join(map(quote, parameters))}]",
        f"def emittedSignature := {quote(cpp_signature)}",
        "theorem signatureAccepted : checkNativeParameters sourceParameters emittedSignature = true := by native_decide",
        "example : checkNativeParameters sourceParameters.reverse emittedSignature = false := by native_decide",
        f"def originalSource := {quote((probe / 'Probe.rebeca').read_text())}",
        'theorem sourceAccepted : checkSourceProjection originalSource "Probe" "start" '
        "sourceParameters sourceFields wireEntries = true := by native_decide",
        "def sourceBuild := certify (lookupFields sourceFields (fun _ _ => 0)) wireEntries wireCalls",
        "def sourceCertificate := sourceBuild.get (by decide)",
        "theorem sourceBuilt : sourceBuild = some sourceCertificate := by rfl",
        "#check source_checked_handler_exact sourceAccepted signatureAccepted sourceBuilt",
        'example : checkSourceProjection originalSource "Probe" "start" '
        "sourceParameters sourceFields (wireEntries.drop 1) = false := by native_decide",
        'example : checkSourceProjection originalSource "Probe" "start" '
        "sourceParameters.reverse sourceFields wireEntries = false := by native_decide",
        'example : checkSourceProjection originalSource "Probe" "start" '
        "sourceParameters [.scalar \"count\", .scalar \"spare\", .array \"values\" 3, .array \"unused\" 2] wireEntries = false := by native_decide",
    ])
    native_calls = [f"⟨{line}, wireCalls[{i}]⟩" for i, line in enumerate(receiver_lines)]
    lines.extend([
        "open AriaNativeSendText",
        f"def nativeCalls : List Call := [{', '.join(native_calls)}]",
        f"def generatedCpp := {quote(source)}",
        'theorem nativeAccepted : checkNativeHandler generatedCpp "Probe" "start" '
        "sourceParameters wireEntries nativeCalls = true := by native_decide",
        "#check accepted_handler_run sourceAccepted nativeAccepted sourceBuilt",
        'def swapped := generatedCpp.replace "myID, __aria_send_arg_0, __aria_send_arg_1" '
        '"myID, __aria_send_arg_1, __aria_send_arg_0"',
        'example : checkNativeHandler swapped "Probe" "start" sourceParameters wireEntries '
        "nativeCalls = false := by native_decide",
        'def wrongReceiver := generatedCpp.replace "(temp0=_ref_self," "(temp0=_ref_sender,"',
        'example : checkNativeHandler wrongReceiver "Probe" "start" sourceParameters wireEntries '
        "nativeCalls = false := by native_decide",
        'def wrongSender := generatedCpp.replace "myID, __aria_send_arg_0" "0, __aria_send_arg_0"',
        'example : checkNativeHandler wrongSender "Probe" "start" sourceParameters wireEntries '
        "nativeCalls = false := by native_decide",
        'def extra := generatedCpp.replace "_RETURN_POINT_START:" "assertion(false); _RETURN_POINT_START:"',
        'example : checkNativeHandler extra "Probe" "start" sourceParameters wireEntries '
        "nativeCalls = false := by native_decide",
    ])
    fixture = out / "SendAstFixture.lean"
    fixture.write_text("import NativeSendText\n\n" + "\n".join(lines) + "\n")
    subprocess.run([str(options.lean.resolve()), str(fixture)], check=True)


if __name__ == "__main__":
    main()
