import NativeRuntimeInvariants
import NativeCheckedFloatCast

namespace AriaNativeMessageIds

open AriaLocalSviStorage AriaNativeRuntimeInvariants AriaNativeRuntimeRefinement

/-- Unsigned little-endian bytes, in the same order as writeMessageId. -/
def encode (id : Nat) : List Nat :=
  [id % 256, id / 256 % 256, id / 65536 % 256, id / 16777216 % 256]

def decode : List Nat → Nat
  | b0 :: b1 :: b2 :: b3 :: _ => b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
  | _ => 0

theorem decode_encode (id : Nat) (fits : id < 4294967296) : decode (encode id) = id := by
  simp only [encode, decode]
  omega

theorem preserves_empty_marker {id : Nat} (fits : id < 4294967296) :
    decode (encode id) = 0 ↔ id = 0 := by
  rw [decode_encode id fits]

theorem distinct_ids_have_distinct_bytes {a b : Nat}
    (aFits : a < 4294967296) (bFits : b < 4294967296) :
    encode a = encode b ↔ a = b := by
  constructor
  · intro same
    have decoded := congrArg decode same
    simpa only [decode_encode a aFits, decode_encode b bFits] using decoded
  · exact congrArg encode

def messageBytes (messages : List Nat) : List Nat :=
  encodeRows (messages.map encode)

def messageIds (slots : Nat) (bytes : List Nat) : List Nat :=
  (decodeRows 4 slots bytes).map decode

private theorem message_rows_width (messages : List Nat) :
    ∀ row ∈ messages.map encode, row.length = 4 := by
  intro row member
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
  rfl

theorem message_bytes_length (messages : List Nat) :
    (messageBytes messages).length = messages.length * 4 := by
  simpa [messageBytes] using rows_encoded_length 4 (messages.map encode) (message_rows_width messages)

theorem message_column_roundtrip (messages : List Nat)
    (fits : ∀ id ∈ messages, id < 4294967296) :
    messageIds messages.length (messageBytes messages) = messages := by
  have exactRows := rows_roundtrip 4 (messages.map encode) (message_rows_width messages)
  rw [List.length_map] at exactRows
  simp only [messageIds, messageBytes, exactRows, List.map_map]
  clear exactRows
  induction messages with
  | nil => rfl
  | cons id tail ih =>
    simp only [List.map_cons, Function.comp_apply]
    rw [decode_encode id (fits id List.mem_cons_self), ih (fun x member =>
      fits x (List.mem_cons_of_mem _ member))]

/-- Replace the former one-byte message column. Sender, payload and
    state columns keep their reference order. -/
def widePack (w : Words) : List Nat :=
  messageBytes w.messages ++ (pack w).drop w.messages.length

def wideRestore (slots width : Nat) (bytes : List Nat) : Words :=
  let messageColumn := bytes.take (slots * 4)
  let rest := bytes.drop (slots * 4)
  let words := restore slots width (List.replicate slots 0 ++ rest)
  { words with messages := messageIds slots messageColumn }

theorem wide_snapshot_roundtrip (w : Words) {slots width : Nat}
    (layout : WellPacked w slots width) (fits : ∀ id ∈ w.messages, id < 4294967296) :
    wideRestore slots width (widePack w) = w := by
  have columnLength : (messageBytes w.messages).length = slots * 4 :=
    (message_bytes_length w.messages).trans (congrArg (· * 4) layout.1)
  have row := message_column_roundtrip w.messages fits
  rw [layout.1] at row
  let withoutIds : Words := {w with messages := List.replicate slots 0}
  have payload := stored_words_roundtrip withoutIds slots width (by simp [withoutIds])
    layout.2.1 layout.2.2.1 layout.2.2.2
  have combined : List.replicate slots 0 ++ (pack w).drop w.messages.length = pack withoutIds := by
    simp [pack, List.append_assoc, withoutIds]
  simp only [wideRestore, widePack]
  rw [← columnLength, List.take_left, List.drop_left, combined, payload, row]

theorem restored_dispatch_id
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot id : Nat}
    (layout : WellPacked w slots width)
    (fits : ∀ msg ∈ w.messages, msg < 4294967296)
    (interned : probe before (widePack w) (order (widePack w)) = some index)
    (later : InternRun order (writeBytes before (widePack w) index) after)
    (selected : w.messages[slot]? = some id) :
    (AriaScalarSnapshot.promote slot
      (wideRestore slots width ((after index).getD [])).messages).head? = some id := by
  have saved := (save_reads_exact_bytes (probe_hit interned)).1
  rw [run_preserves_bytes later saved, Option.getD_some, wide_snapshot_roundtrip w layout fits]
  exact AriaScalarSnapshot.promoted_head slot w.messages id selected

/-- The generated switch tests the restored head. The sentinel cannot
    claim a positive declared ID even after a table lookup and promotion. -/
theorem restored_dispatch_uses_same_handler
    {Handler : Type} (handlers : Nat → Option Handler)
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot id : Nat} {handler : Handler}
    (layout : WellPacked w slots width)
    (fits : ∀ msg ∈ w.messages, msg < 4294967296)
    (interned : probe before (widePack w) (order (widePack w)) = some index)
    (later : InternRun order (writeBytes before (widePack w) index) after)
    (selected : w.messages[slot]? = some id) (nonempty : id ≠ 0)
    (registered : handlers id = some handler) :
    let queued := (AriaScalarSnapshot.promote slot
      (wideRestore slots width ((after index).getD [])).messages).headD 0
    (if queued = 0 then none else handlers queued) = some handler := by
  dsimp only
  have head := restored_dispatch_id layout fits interned later selected
  cases queue : AriaScalarSnapshot.promote slot
    (wideRestore slots width ((after index).getD [])).messages with
  | nil => simp [queue] at head
  | cons first rest =>
    have same : first = id := by simpa [queue] using head
    simp [same, nonempty, registered]

theorem wide_snapshot_size (w : Words) {slots width : Nat}
    (layout : WellPacked w slots width) :
    (widePack w).length = slots * (5 + width) + w.store.length := by
  have payloadLength := rows_encoded_length width w.payloads layout.2.2.2
  have dropIds : (pack w).drop w.messages.length = w.senders ++ encodeRows w.payloads ++ w.store := by
    simp [pack, List.append_assoc]
  have columnLength := message_bytes_length w.messages
  rw [widePack, dropIds]
  simp only [List.length_append, columnLength, payloadLength,
    layout.1, layout.2.1, layout.2.2.1, Nat.mul_add]
  omega

open AriaNativeCheckedFloatCast in
/-- Start with the widened physical snapshot, then recover an IEEE
    argument at a valid offset and check the destination cast. -/
theorem wide_restored_parameter_cast (target : Target) (format : Format)
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot offset : Nat} {row : List Nat}
    (layout : WellPacked w slots width)
    (fits : ∀ msg ∈ w.messages, msg < 4294967296)
    (interned : probe before (widePack w) (order (widePack w)) = some index)
    (later : InternRun order (writeBytes before (widePack w) index) after)
    (selected : w.payloads[slot]? = some row)
    (inPayload : offset + format.byteWidth ≤ width) :
    let restored := wideRestore slots width ((after index).getD [])
    ∃ bytes, restored.payloads[slot]? = some bytes ∧
      format.byteWidth ≤ (bytes.drop offset).length ∧
      observedFor target (executeFor target (decodeParameter format (bytes.drop offset))) =
        referenceFor target (decodeParameter format (row.drop offset)) := by
  dsimp only
  have saved := (save_reads_exact_bytes (probe_hit interned)).1
  rw [run_preserves_bytes later saved, Option.getD_some, wide_snapshot_roundtrip w layout fits]
  have rowWidth := layout.2.2.2 row (List.mem_of_getElem? selected)
  refine ⟨row, selected, ?_, execute_for_matches_reference _ _⟩
  rw [List.length_drop, rowWidth]
  omega

#print axioms decode_encode
#print axioms wide_snapshot_roundtrip
#print axioms wide_snapshot_size
#print axioms wide_restored_parameter_cast
#print axioms restored_dispatch_uses_same_handler

end AriaNativeMessageIds
