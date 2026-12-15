#!/usr/bin/env python3
"""Extract a Lean witness for the implemented local SVI comparison and queue move."""

import argparse
from pathlib import Path
import re


COMPARISONS = (("<", "lt"), ("<=", "le"), ("==", "eq"), ("!=", "ne"), (">=", "ge"), (">", "gt"))
COLUMNS = {
    "messageQueue": "MessageId",
    "senderQueue": "ActorId",
    "paramQueue": "byte*",
    "executionTime": "TIME_TYPE",
    "deadline": "TIME_TYPE",
}


def require(pattern, source, description):
    match = re.search(pattern, source, re.S)
    if match is None:
        raise ValueError(f"{description} has changed; review its Lean correspondence")
    return match


def extract(root):
    resources = root / "src/main/resources/vtl"
    java = (root / "src/main/java/org/rebecalang/rmc/NullaryQueueCertificate.java").read_text()
    table = require(r'Integer mask = Map\.of\(([^()]*)\)\s*\.get\(condition\.getOperator\(\)\);',
                    java, "Java comparison table")[1]
    entries = re.findall(r'"([^"]+)"\s*,\s*(\d+)', table)
    if len(entries) != len(COMPARISONS) or {op for op, _ in entries} != {op for op, _ in COMPARISONS}:
        raise ValueError("Unexpected operator in the Java comparison table")
    masks = dict(entries)
    require(r'rows\.add\(List\.of\(actor, selected\.getKey\(\), peer\.getKey\(\), '
            r'guard\.mask\(\), guard\.bound\(\)\)\);',
            java, "Java local SVI row layout")

    ft = (resources / "timedrebeca/analyzer/FTTSPatchTemplate.vm").read_text()
    local = require(r'#if\(\$conditionalLocalSvi\)(.*?)#if\(\$dynamicCondGuards\)',
                    ft, "local SVI template")[1]
    bit = require(
        r'const int argument = AbstractActor::readMessageInt\(rebecs\[r\]->paramQueue\[k\]\);\s*'
        r'int comparison = argument < row\[4\] \? (\d+) : \(argument == row\[4\] \? (\d+) : (\d+)\);\s*'
        r'bool active = \(row\[3\] & comparison\) != 0;',
        local, "C++ selected-slot comparison",
    )
    require(r'if \(!active\) \{\s*choices\.push_back\(\{r, message, "cond_inactive_local_svi", \{k\}\}\);',
            local, "selected occurrence")

    analyzer = (resources / "timedrebeca/analyzer/AbstractTimedRebecaAnalyzerCPPTemplate.vm").read_text()
    body = require(
        r'::changeOrder\(int rebecId, int alternativesCounter\) \{\s*'
        r'for\(int shiftQueue = alternativesCounter; shiftQueue > 0; shiftQueue--\) \{([^{}]*)\}\s*\}',
        analyzer, "right-to-left promotion loop",
    )[1]
    swaps = re.findall(
        r'typedSwap\(rebecs\[rebecId\]->(\w+)\[shiftQueue\],\s*'
        r'rebecs\[rebecId\]->\1\[shiftQueue - 1\],\s*([\w*]+)\)', body,
    )
    expected = len(swaps) == len(COLUMNS) and dict(swaps) == COLUMNS
    if not expected or any(line.count("typedSwap(") != 1 for line in body.strip().splitlines()):
        raise ValueError("Native promotion no longer swaps exactly the five queue columns")
    actor = (resources / "common/ReactiveClassCPPTemplate.vm").read_text()
    require(r'#if\(\$parameters.size\(\) == 1 && \$parameters.get\(0\).getType\(\).getTypeName\(\) == "int" &&\s*'
            r'!\$ArrayType.getClass\(\).isAssignableFrom\(\$parameters.get\(0\).getType\(\).getClass\(\)\)\)\s*'
            r'return msgsrv\$\{methodDeclaration.getName\(\)\}\(readMessageInt\(paramQueue\[0\]\)\);',
            actor, "single-int dispatcher")
    shared = (resources / "common/AbstractActorCPPTemplate.vm").read_text()
    require(r'int AbstractActor::readMessageInt\(const byte\* payload\) \{\s*int value;\s*'
            r'memcpy\(&value, payload, sizeof\(value\)\);\s*return value;\s*\}',
            shared, "shared decoder")
    coefficients = require(
        r'const byte AbstractActor::coeff\[\] = \{([^{}]*)\};',
        shared, "C++ Boolean coefficients",
    )[1]
    boolean_masks = [int(value, 16) for value in re.findall(r'0x[0-9A-Fa-f]+', coefficients)]
    if len(boolean_masks) != 8:
        raise ValueError("Expected eight Boolean coefficients")
    macros = (resources / "common/Macros.vm").read_text()
    require(r'\(bool\) \(\$arrayName \[\$indexName\] & AbstractActor::coeff\[\$booleanCounter\]\)',
            macros, "C++ Boolean reader")
    return masks, bit.groups(), boolean_masks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--module", choices=("LocalSviNative", "AriaProofs.LocalSviNative"),
                        default="LocalSviNative")
    args = parser.parse_args()
    masks, (less, equal, greater), boolean_masks = extract(args.root)
    cases = "\n".join(f"  | .{name} => {masks[op]}" for op, name in COMPARISONS)
    args.output.write_text(f"""import {args.module}

open AriaSendAnalysis AriaLocalSviNative

def implementationMask : Comparison → Nat
{cases}

def implementationBit (a b : Int) : Nat :=
  if a < b then {less} else if a = b then {equal} else {greater}

theorem implementationComparison (op : Comparison) (a b : Int) :
    ((implementationMask op &&& implementationBit a b) != 0) = true ↔ op.holds a b := by
  apply checked_native_comparison
  · intro a b
    rfl
  · intro op
    cases op <;> rfl

def implementationInactiveAtDispatch :=
  inactive_at_dispatch implementationMask implementationBit implementationComparison

def implementationBooleanMasks : List Nat := {boolean_masks}

theorem implementationBooleanCoefficient (slot : Nat) (valid : slot < 8) :
    implementationBooleanMasks[slot]? = some (2 ^ slot) := by
  have all : (List.range 8).all
      (fun i => decide (implementationBooleanMasks[i]? = some (2 ^ i))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp all slot (List.mem_range.mpr valid))

#print axioms implementationBooleanCoefficient
#print axioms implementationComparison
#print axioms implementationInactiveAtDispatch
""")


if __name__ == "__main__":
    main()
