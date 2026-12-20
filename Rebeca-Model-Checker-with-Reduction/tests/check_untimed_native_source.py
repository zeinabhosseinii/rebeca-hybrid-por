#!/usr/bin/env python3
"""Check the native loop shapes and extract their counter constants for Lean."""

import argparse
from pathlib import Path
import re


def compact(text):
    return re.sub(r"\s+", "", text)


def after(source, marker):
    before, found, suffix = source.partition(marker)
    if not found:
        raise ValueError(f"Native source no longer contains {marker}")
    return suffix


def check_sequence(source, items):
    for item in items:
        source = after(source, compact(item))


def extract(root):
    analyzer_folder = root / "src/main/resources/vtl/timedrebeca/analyzer"
    analyzer = compact((analyzer_folder / "AbstractTimedRebecaAnalyzerCPPTemplate.vm").read_text())
    prefix = after(analyzer, "AbstractTimedRebecaAnalyzer::getNumberOfAlternatives(")
    prefix = prefix.split("returnnumberOfAlternatives;")[0]
    initial = re.search(r"intnumberOfAlternatives=(\d+);", prefix)
    if initial is None:
        raise ValueError("Unrecognised native prefix index")
    check_sequence(prefix, [
        "long baseTime = rebecs[rebecId]->executionTime[0];",
        "int basePriority = rebecs[rebecId]->messagePriorities[rebecs[rebecId]->messageQueue[0]];",
        "while ((numberOfAlternatives < rebecs[rebecId]->maxQueueLength) &&",
        "(rebecs[rebecId]->messageQueue[numberOfAlternatives]) &&",
        "(rebecs[rebecId]->executionTime[numberOfAlternatives] == baseTime) &&",
        "(rebecs[rebecId]->messagePriorities[rebecs[rebecId]->messageQueue[numberOfAlternatives]] == basePriority)) {",
        "numberOfAlternatives++;",
    ])

    checker = compact((analyzer_folder / "FTTSPatchTemplate.vm").read_text())
    initial_state = after(checker, "voidTimedModelChecker::storeInitialState()")
    initial_state = initial_state.split("voidTimedModelChecker::doTimedModelChecking(", 1)[0]
    check_sequence(initial_state, [
        "bool hasPending = false;",
        "if (!rebecs[r]->messageQueue[0]) continue;",
        "hasPending = true;",
        "current = storeRecentlyCreatedState(result, shift, NULL, 0, 0);",
        'if (!hasPending) { throw DeadlockException("Deadlock"); }',
    ])
    dispatch = after(checker, "longTimedModelChecker::executeRebec(")
    check_sequence(dispatch, [
        "int nextRebecTime = MAX_TIME;",
        "bool hasPending = false;",
        "int index = (rebecId == r2 ? 1 : 0);",
        "if (index < rebecs[r2]->maxQueueLength && rebecs[r2]->messageQueue[index]) {",
        "hasPending = true;",
        "nextRebecTime = min(rebecNextMessageTime, nextRebecTime);",
        'if (!hasPending) { current = newState; throw DeadlockException("Deadlock"); }',
    ])
    storage = compact((root / "src/main/resources/vtl/common/StorableActorPatchTemplate.vm").read_text())
    check_sequence(after(storage, "longAbstractActor::marshalActor()"), [
        "byte currentValues[ariaStorageLength(stateSize)];",
        "memset(currentValues, 0, stateSize);",
        "marshalActorToArray(currentValues);",
        "return storeLocalState(currentValues);",
    ])
    restore = after(storage, "voidAbstractActor::unmarshalActor(")
    check_sequence(restore, [
        "byte* currentValues = getTable()[stateId];",
        "unmarshalActorFromArray(currentValues);",
    ])
    intern = after(storage, "longAbstractActor::storeLocalState(")
    check_sequence(intern, [
        "h = stateNum = hashCode(currentValues);",
        "if (table[stateNum] == null) {",
        "memcpy(table[stateNum], currentValues, sizeof(byte) * stateSize);",
        "return stateNum;",
        "if (!memcmp(table[stateNum], currentValues, sizeof(byte) * stateSize)) {",
        "return stateNum;",
        "stateNum = (stateNum < (1 << hashmapSize)-1)? stateNum+1 : 0;",
    ])
    checker = after(checker, "voidTimedModelChecker::doTimedModelChecking(")
    check_sequence(checker, [
        "int highestPriority = std::numeric_limits<int>::max();",
        "for (int r = 0; r < REBEC_COUNT; r++) {",
        "if (!rebecs[r]->messageQueue[0]) continue;",
        "TIME_TYPE execTime = (max(rebecs[r]->getNow(), rebecs[r]->executionTime[0]));",
        "if (execTime > currentTime) { continue; }",
        "highestPriority = min(rebecs[r]->getPriority(), highestPriority);",
    ])
    full = after(checker, 'cerr<<"POR_FULLstate="')
    slot = re.search(r"for\(intalternativesCounter=(\d+);alternativesCounter"
                     r"<numberOfAlternatives;alternativesCounter\+\+\)", full)
    if slot is None:
        raise ValueError("Unrecognised native outer slot loop")
    check_sequence(full, [
        "for (int r = 0; r < REBEC_COUNT; r++) {",
        "if (rebecs[r]->getPriority() != highestPriority) continue;",
        "if (!rebecs[r]->messageQueue[0]) continue;",
        "TIME_TYPE execTime = (max(rebecs[r]->getNow(), rebecs[r]->executionTime[0]));",
        "if (execTime > currentTime) { continue; }",
        "int numberOfAlternatives = getNumberOfAlternatives(r, execTime);",
        slot[0],
        "#ifdef PO if (isEquivalentQueueAlternative(r, alternativesCounter)) continue; #endif",
        "do { changeOrder(r, alternativesCounter);",
        "nonDetTrans = executeRebec(r);",
        "unmarshalRebecs(current.state->rebsIndex, current.state->shiftTimes[current.stateActiveBundleNumber].shift);",
        "} while (nonDetTrans > 0);",
    ])
    actor = compact((analyzer_folder.parent / "actor/AbstractTimedActorCPPTemplate.vm").read_text())
    policy = after(actor, "voidAbstractTimedActor::applyPolicy(")
    check_sequence(policy, [
        "while ((cnt > 0) && (executionTime[cnt] == executionTime[cnt - 1]) && !(cnt == 1 && (isSendToSelf",
        "if (messagePriorities[messageQueue[cnt]] > messagePriorities[messageQueue[cnt - 1]]) break;",
        "if (messageQueue[cnt] > messageQueue[cnt - 1]) break;",
        "if (senderQueue[cnt] > senderQueue[cnt - 1]) break;",
        "if (deadline[cnt] > deadline[cnt - 1]) break;",
        "#else const int payloadOrder = compareMessagePayload(messageQueue[cnt],",
        "paramQueue[cnt], paramQueue[cnt - 1]); #endif",
        "if (payloadOrder >= 0) break;",
        "typedSwap(messageQueue[cnt], messageQueue[cnt - 1], MessageId)",
        "cnt--;",
    ])
    common = analyzer_folder.parent.parent / "common"
    actor_key = compact((common / "AbstractActorCPPTemplate.vm").read_text())
    check_sequence(after(actor_key, "voidactorReferenceKey("), [
        "const ActorId id = actor ? actor->myID : 0;",
        "key[0] = actor ? 1 : 0;",
        "key[1] = static_cast<unsigned char>(id >> 24);",
        "key[2] = static_cast<unsigned char>(id >> 16);",
        "key[3] = static_cast<unsigned char>(id >> 8);",
        "key[4] = static_cast<unsigned char>(id);",
        "actorReferenceKey(left, leftKey);",
        "actorReferenceKey(right, rightKey);",
        "return memcmp(leftKey, rightKey, sizeof(leftKey));",
    ])
    layout = compact((common / "ReactiveClassCPPTemplate.vm").read_text())
    check_sequence(after(layout, "Actor::compareMessagePayload("), [
        "size_t offset = 0;",
        "size_t scalarStart = 0;",
        "offset + $TypesAnalysisUtilities.getInstance().getTypeSizeLabel($paramType);",
        "memcmp(left + scalarStart, right + scalarStart, offset - scalarStart);",
        "offset += REACTIVE_CLASS_SIZE",
        "memcpy(&a, left + offset, sizeof(a));",
        "memcpy(&b, right + offset, sizeof(b));",
        "compareActorReferences(a, b);",
        "scalarStart = offset;",
        "$baseType != $typeSystem.BOOLEAN_TYPE",
        "offset += $TypesAnalysisUtilities.getInstance().getTypeSizeLabel($paramType);",
        "memcmp(left + scalarStart, right + scalarStart, maxParamLength - scalarStart);",
    ])
    translator = (root / "src/main/java/org/rebecalang/rmc/corerebeca/translator/"
                  "CoreRebecaNondetExpressionTranslator.java").read_text()
    indexed = after(compact(translator), "privateStringtranslateIndexedChoice(")
    indexed = indexed.split("publicStringtranslateWeightedChoices(", 1)[0]
    cursor = re.search(r'"staticint"\+cursor\+"=(\d+);"', indexed)
    if cursor is None:
        raise ValueError("Unrecognised C++ cursor start")
    check_sequence(indexed, [
        '"bool " + used + " = false;"',
        'appendAlternatives(value, expression, cursor);',
        '"if (++" + cursor + " < " + alternatives + ") return 1;"',
        'cursor + " = 0;"',
    ])
    check_sequence(indexed, [
        '"ChoiceReplay choiceReplay(choicePath);"',
        '"if (choiceReplay.advance()) return 1;"',
        '" = choiceReplay.select("',
        'for (int index = 0; index < alternatives; index++)',
        'value.append(cursor).append(" == ").append(index)',
    ])
    reactive = compact((root / "src/main/resources/vtl/common/ReactiveClassCPPTemplate.vm").read_text())
    check_sequence(after(reactive, "classChoiceReplay"), [
        "size_t depth = 0;",
        "if (depth == path.size()) path.push_back({0, width});",
        "return path[depth++].index;",
        "path.resize(depth);",
        "while (!path.empty()) {",
        "ChoiceCursor& cursor = path.back();",
        "if (++cursor.index < cursor.width) return true;",
        "path.pop_back();",
        "return false;",
    ])
    check_sequence(after(reactive, "Actor::marshalActorToArray("), [
        "writeMessageId(array + marshalIndex, messageQueue[i]);",
        "writeActorId(array + marshalIndex, senderQueue[i]);",
        "array[marshalIndex++] = paramQueue[i][j];",
        "marshalVariablesToArray(&array[marshalIndex]);",
    ])
    check_sequence(after(reactive, "Actor::unmarshalActorFromArray("), [
        "shift = 0;",
        "messageQueue[i] = readMessageId(array + index);",
        "senderQueue[i] = readActorId(array + index);",
        "paramQueue[i][j] = array[index++];",
        "unmarshalVariablesFromArray(&array[index]);",
    ])
    timed_storage = compact((analyzer_folder.parent / "StorableTimedActorPatchTemplate.vm").read_text())
    check_sequence(timed_storage, [
        "if (current == MAX_TIME || stored == MAX_TIME) return current == stored;",
        "return static_cast<long long>(current) - stored == shift;",
        "unmarshalActor(stateNo);",
        "memcpy(executionTime, frame.executionTime, maxQueueLength * sizeof(TIME_TYPE));",
        "memcpy(deadline, frame.deadline, maxQueueLength * sizeof(TIME_TYPE));",
        "executionTime[cnt] += shiftTime;",
        "if (deadline[cnt] != MAX_TIME) deadline[cnt] += shiftTime;",
        "_ref_now = frame.now + shiftTime;",
        "!deadlineMatchesShift(deadline[cnt2], (*it).deadline[cnt2 - shift], diff)",
        "!deadlineMatchesShift(src->deadline[cnt2], (*it).deadline[cnt2 - src->shift], diff)",
    ])
    return tuple(int(match[1]) for match in (initial, slot, cursor))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--module", choices=("UntimedNativeBridge", "AriaProofs.UntimedNativeBridge"),
                        default="UntimedNativeBridge")
    args = parser.parse_args()
    prefix, slot, cursor = extract(args.root)
    args.output.write_text(f"""import {args.module}

open AriaUntimedNative

def implementationPrefixStart : Nat := {prefix}
def implementationSlotStart : Nat := {slot}
def implementationCursorStart : Nat := {cursor}

theorem checkedStarts :
    implementationPrefixStart = 1 ∧ implementationSlotStart = 0 ∧ implementationCursorStart = 0 := by
  decide

theorem implementationChoiceExact (options : List α) (value : α) :
    value ∈ (cursorPositions options.length implementationCursorStart options.length).filterMap
      (fun i => options[i]?) ↔ value ∈ options := by
  rw [checkedStarts.2.2]
  exact native_single_choice_exact options value

#print axioms checkedStarts
#print axioms implementationChoiceExact
""")


if __name__ == "__main__":
    main()
