"""Extract the compiled list walker from the exact audit class used in replay."""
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


def extract(directory):
    text = subprocess.check_output(
        ["javap", "-p", "-c", "-classpath", str(directory), "HandlerAstAudit"], text=True)
    check_projection(text)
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
