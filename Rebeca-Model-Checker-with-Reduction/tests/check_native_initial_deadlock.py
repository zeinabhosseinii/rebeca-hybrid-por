#!/usr/bin/env python3
"""Run generated checkers on empty, drained, and zero-capacity queues."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from xml.etree import ElementTree

from check_scalar_cpp_translation import method, same_tokens
from run_cycle_barriers import ROOT, compile_run
from validate_local_svi_gate import run_tool


def run_case(output, jar, case):
    name, slots, initial, handler, verdict = case
    case_dir = output / name
    case_dir.mkdir()
    source = case_dir / "Worker.rebeca"
    source.write_text(
        f"reactiveclass Worker({slots}) {{ Worker() {{ {initial} }} "
        f"msgsrv tick() {{ {handler} }} }}\nmain {{ Worker worker():(); }}\n"
    )
    run_tool(["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA", "-v", "2.3",
              "-o", case_dir], case_dir, "generate.log")
    actual = compile_run(case_dir, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if actual["result"] != verdict:
        raise ValueError((name, actual, verdict))
    return name, actual


def run_destination(output, jar, extension, capacity):
    name = f"{extension.lower()}-destination-{capacity}"
    case_dir = output / name
    case_dir.mkdir()
    source = case_dir / "Destination.rebeca"
    source.write_text(f"""
reactiveclass Source(1) {{
    knownrebecs {{ Destination dest; }}
    Source() {{ self.start(); }}
    msgsrv start() {{
        int base = 5;
        dest.deliver(base + 4);
        dest.deliver(base + 2);
        if ({capacity} < 2) {{
            assertion(false, "continued after queue overflow");
        }}
    }}
}}
reactiveclass Destination({capacity}) {{
    knownrebecs {{ Source origin; }}
    statevars {{ int total; int received; }}
    Destination() {{ total = 0; received = 0; }}
    msgsrv deliver(int value) {{
        assertion(sender == origin, "wrong sender");
        total = total + value;
        received = received + 1;
        if (received == 2 && total == 16) {{
            assertion(false, "both payloads arrived");
        }}
    }}
}}
main {{ Source origin(dest):(); Destination dest(origin):(); }}
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", extension, "-v", "2.3",
              "-o", case_dir], case_dir, "generate.log")
    runtime = (case_dir / "AbstractActor.cpp").read_text()
    _, enqueue = method(runtime, "AbstractActor::enqueueMessage")
    same_tokens(enqueue, """
        if (maxQueueLength > 0) {
            while (queueTail < maxQueueLength - 1 && messageQueue[queueTail]) {
                queueTail++;
            }
            if (!messageQueue[queueTail]) {
                messageQueue[queueTail] = message;
                senderQueue[queueTail] = sender;
                return;
            }
        }
        throw QueueOverflowException(string("Queue overflow in ") + string(myName), this);
    """, "destination queue scan and overflow")
    _, copy = method(runtime, "AbstractActor::enqueue")
    same_tokens(copy, """
        for (int cnt = 0; cnt < size; cnt++) {
            queue[queueTail][cnt] = message[cnt];
        }
    """, "destination payload copy")
    _, deliver = method((case_dir / "DestinationActor.cpp").read_text(),
                        "DestinationActor::_msg_deliver")
    same_tokens(deliver, """
        queueTail = 0;
        enqueueMessage(DELIVER, senderId);
        if (maxParamLength != 0) {
            int index = 0;
            byte paramsValues[maxParamLength];
            memset(paramsValues, 0, maxParamLength);
            memcpy(&paramsValues[index], &_ref_value, (1 * INT_SIZE));
            index += (1 * INT_SIZE);
            enqueue(paramQueue, paramsValues, maxParamLength);
        }
    """, "generated destination handler stub")
    actual = compile_run(case_dir, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    verdict, diagnostic = (("assertion failed", "both payloads arrived") if capacity == 2
                           else ("queue overflow", "Queue overflow in dest"))
    reports_detail = capacity == 2 or extension == "CORE_REBECA"
    report = (case_dir / "report.xml").read_text()
    if actual["result"] != verdict or (reports_detail and diagnostic not in report):
        raise ValueError((name, actual, verdict, diagnostic))
    if capacity == 2:
        states = ElementTree.fromstring(report).findall(".//rebec[@name='dest']")
        queues = [tuple(entry.text for entry in state.findall("queue/message"))
                  for state in states]
        expected = (("deliver(7)", "deliver(9)") if extension == "TIMED_REBECA"
                    else ("deliver(9)", "deliver(7)"))
        if expected not in queues:
            raise ValueError((name, "unexpected payload order", expected, queues))
    return name, actual


def run_send_obligations(output, jar):
    directory = output / "send-obligations"
    directory.mkdir()
    source = directory / "Probe.rebeca"
    source.write_text("""
reactiveclass Probe(4) {
    statevars { int count, spare; int[2] values, unused; }
    Probe() { count = 0; values[0] = -258; self.start(21, 34); }
    msgsrv start(int unusedFirst, int unusedSecond) {
        self.deliver(values[count++], count++) after(-1);
        self.deliver(7, 9);
    }
    msgsrv orderDependent() { self.deliver(count++, count++); }
    msgsrv deliver(int a, int b) {
        assertion(a == -258 && b == 1 && count == 2, "incorrect send arguments");
        assertion(false, "deliver reached");
    }
}
main { Probe probe():(); }
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA", "-v", "2.3",
              "-o", directory], directory, "generate.log")
    generated = (directory / "ProbeActor.cpp").read_text()
    update = "ariaPostUpdateInt(_ref_count, AriaIntOp::add)"
    ordered = (f"auto __aria_send_arg_0 = {update}; "
               f"auto __aria_send_arg_1 = {update}; ")
    if (ordered not in generated or
            "_timed_msg_deliver(myID, __aria_send_arg_0, __aria_send_arg_1," not in generated):
        raise ValueError("C++ send arguments are not evaluated left to right")
    # Observe the complete encoded payload at the actual queue write.
    copy = "enqueue(paramQueue, paramsValues, maxParamLength);"
    if copy not in generated:
        raise ValueError("Payload enqueue instrumentation anchor changed")
    (directory / "ProbeActor.cpp").write_text(generated.replace(copy, """
            if (index == 8) {
                std::cerr << "packed int payload:";
                for (int byteIndex = 0; byteIndex < maxParamLength; ++byteIndex)
                    std::cerr << ' ' << static_cast<unsigned int>(
                        static_cast<unsigned char>(paramsValues[byteIndex]));
                std::cerr << std::endl;
            }
""" + copy))
    runtime = directory / "AbstractTimedActor.cpp"
    original = runtime.read_text()
    marker = "    timeEnqueue(this->executionTime, executionTime);"
    if original.count(marker) != 1:
        raise ValueError("Timed enqueue instrumentation anchor changed")
    runtime.write_text(original.replace(marker, """
    if (queueTail == 2 && this->executionTime[0] == 0 && this->executionTime[1] == -1)
        std::cerr << "observed unsorted executing head" << std::endl;
""" + marker))
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    errors = (directory / "errors.log").read_text()
    if ("packed int payload: 254 254 255 255 1 0 0 0" not in errors.splitlines()
            or "observed unsorted executing head" not in errors
            or result["result"] != "assertion failed"
            or "deliver reached" not in (directory / "report.xml").read_text()):
        raise ValueError((directory, result))
    return result


def run_equal_time_self_sends(output, jar):
    directory = output / "equal-time-self-sends"
    directory.mkdir()
    source = directory / "Probe.rebeca"
    source.write_text("""
reactiveclass Probe(4) {
    Probe() { self.start(); }
    msgsrv start() { self.deliver(9); self.deliver(7); }
    msgsrv deliver(int value) {
        assertion(value == 9, "FTTS dispatched seven first");
        assertion(false, "append order dispatched nine first");
    }
}
main { Probe probe():(); }
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA", "-v", "2.3",
              "-o", directory], directory, "generate.log")
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    report = (directory / "report.xml").read_text()
    if (result["result"] != "assertion failed" or "FTTS dispatched seven first" not in report
            or "append order dispatched nine first" in report):
        raise ValueError((directory, result))
    return result


def run_send_time_overflow(output, jar, clause):
    directory = output / f"send-{clause}-overflow"
    directory.mkdir()
    source = directory / "Probe.rebeca"
    source.write_text(f"""
reactiveclass Probe(4) {{
    Probe() {{ self.start() after(1); }}
    msgsrv start() {{ self.target() {clause}(2147483647); }}
    msgsrv target() {{ assertion(false, "overflowing send reached target"); }}
}}
main {{ Probe probe():(); }}
""")
    run_tool(["java", "-jar", jar, "-s", source, "-e", "TIMED_REBECA", "-v", "2.3",
              "-o", directory], directory, "generate.log")
    result = compile_run(directory, ["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    if result["result"] != "integer overflow":
        raise ValueError((directory, result))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rmc-jar", type=Path, default=ROOT / "target/rmc-2.14.jar")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir()
    jar = args.rmc_jar.resolve()
    cases = [
        ("initial-idle", 2, "", "", "deadlock"),
        ("drained-by-handler", 2, "self.tick();", "", "deadlock"),
        ("keeps-running", 2, "self.tick();", "self.tick();", "satisfied"),
        ("zero-capacity-idle", 0, "", "", "deadlock"),
        ("zero-capacity-overflow", 0, "self.tick();", "", "queue overflow"),
    ]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name, verdict in pool.map(lambda case: run_case(output, jar, case), cases):
            print(name, verdict, flush=True)
        destinations = [(extension, cap) for extension in ("CORE_REBECA", "TIMED_REBECA")
                        for cap in (0, 1, 2)]
        for name, result in pool.map(lambda case: run_destination(output, jar, *case), destinations):
            print(name, result, flush=True)
    print("send-obligations", run_send_obligations(output, jar), flush=True)
    print("equal-time-self-sends", run_equal_time_self_sends(output, jar), flush=True)
    for clause in ("after", "deadline"):
        print(f"send-{clause}-overflow", run_send_time_overflow(output, jar, clause), flush=True)


if __name__ == "__main__":
    main()
