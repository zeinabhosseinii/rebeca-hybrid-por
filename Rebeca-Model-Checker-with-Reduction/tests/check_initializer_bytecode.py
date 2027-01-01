"""Resolve the initializer's JDK 17 javap listing, including concat recipes."""
from pathlib import Path
import re
import subprocess
import sys

CLASS = "org.rebecalang.rmc.corerebeca.translator.FieldDeclarationStatementTranslator"
STRING = "Ljava/lang/String;"
FACTORY = ("REF_invokeStatic java/lang/invoke/StringConcatFactory.makeConcatWithConstants:"
           "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;"
           "Ljava/lang/String;[Ljava/lang/Object;)Ljava/lang/invoke/CallSite;")


def extract(jar, directory):
    text = subprocess.check_output(["javap", "-p", "-v", "-classpath", str(jar), CLASS],
                                   text=True)
    marker = "private static java.lang.String journalInitializer("
    if text.count(marker) != 1:
        raise ValueError("Expected one journalInitializer")
    method = text.split(marker)[1].split("\n\n", 1)[0]
    if f"descriptor: ({STRING * 4}){STRING}" not in method or "Exception table:" in method:
        raise ValueError("Initializer descriptor or exception handlers changed")
    body = method.split("Code:\n", 1)[1].split("LineNumberTable:", 1)[0].strip().splitlines()
    if body[0].strip() != "stack=7, locals=6, args_size=4":
        raise ValueError(body[0])
    bootstrap = text.split("\nBootstrapMethods:\n", 1)[1]
    out = []
    for line in body[1:]:
        pc, op = line.strip().split(": ", 1)
        if not pc.isdecimal():
            raise ValueError(line)
        op = " ".join(op.split())
        if m := re.fullmatch(r"(aload|astore)[_ ](\d+)", op):
            op = f"{m[1]} {m[2]}"
        elif m := re.fullmatch(r"invokedynamic #\d+, 0 // InvokeDynamic #(\d+):"
                               r"makeConcatWithConstants:\(([^)]*)\)Ljava/lang/String;", op):
            entry = re.search(rf"^  {m[1]}: #\d+ {re.escape(FACTORY)}\n"
                              r"    Method arguments:\n      #\d+ ([^\n]+)\n(?!      )", bootstrap, re.M)
            if not entry or not re.fullmatch(r"(?:\\u0001|\\r\\n|[A-Za-z_=; ])+", entry[1]):
                raise ValueError(op)
            if m[2] != STRING * entry[1].count(r"\u0001"):
                raise ValueError("Unexpected concat arguments")
            op = "concat " + entry[1]
        elif re.fullmatch(r"invokevirtual #\d+ // Method java/lang/String\.contains:"
                          r"\(Ljava/lang/CharSequence;\)Z", op):
            op = "contains"
        elif not re.fullmatch(r"ifne \d+|areturn", op):
            raise ValueError(op)
        out.append(f"{pc} {op}")
    (directory / "initializer.jvm").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    extract(Path(sys.argv[1]), Path(sys.argv[2]))
