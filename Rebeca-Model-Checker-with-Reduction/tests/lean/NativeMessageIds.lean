import NativeRuntimeInvariants
import NativeCheckedFloatCast
import NativeHandlerConformance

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

/-- Both ID columns precede the payload rows and actor-local fields. -/
def widePack (w : Words) : List Nat :=
  messageBytes w.messages ++ (messageBytes w.senders ++ (encodeRows w.payloads ++ w.store))

def wideRestore (slots width : Nat) (bytes : List Nat) : Words :=
  let messageColumn := bytes.take (slots * 4)
  let afterMessages := bytes.drop (slots * 4)
  let senderColumn := afterMessages.take (slots * 4)
  let rest := afterMessages.drop (slots * 4)
  let padding := List.replicate slots 0
  let words := restore slots width (padding ++ padding ++ rest)
  { words with messages := messageIds slots messageColumn, senders := messageIds slots senderColumn }

theorem wide_snapshot_roundtrip (w : Words) {slots width : Nat}
    (layout : WellPacked w slots width)
    (fits : ∀ id ∈ w.messages, id < 4294967296)
    (senderFits : ∀ id ∈ w.senders, id < 4294967296) :
    wideRestore slots width (widePack w) = w := by
  have messageLength := (message_bytes_length w.messages).trans (congrArg (· * 4) layout.1)
  have senderLength := (message_bytes_length w.senders).trans (congrArg (· * 4) layout.2.1)
  have messages := message_column_roundtrip w.messages fits
  have senders := message_column_roundtrip w.senders senderFits
  rw [layout.1] at messages
  rw [layout.2.1] at senders
  let padding := List.replicate slots 0
  let withoutIds : Words := {w with messages := padding, senders := padding}
  have payload := stored_words_roundtrip withoutIds slots width (by simp [withoutIds, padding])
    (by simp [withoutIds, padding]) layout.2.2.1 layout.2.2.2
  unfold wideRestore widePack
  simp only [← messageLength, List.take_left, List.drop_left]
  rw [messageLength, ← senderLength, List.take_left, List.drop_left]
  have combined : List.replicate slots 0 ++ List.replicate slots 0 ++
      (encodeRows w.payloads ++ w.store) = pack withoutIds := by
    simp [pack, withoutIds, padding, List.append_assoc]
  rw [combined, payload, messages, senders]

theorem restored_dispatch_id
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot id : Nat}
    (layout : WellPacked w slots width)
    (fits : ∀ msg ∈ w.messages, msg < 4294967296)
    (senderFits : ∀ id ∈ w.senders, id < 4294967296)
    (interned : probe before (widePack w) (order (widePack w)) = some index)
    (later : InternRun order (writeBytes before (widePack w) index) after)
    (selected : w.messages[slot]? = some id) :
    (AriaScalarSnapshot.promote slot
      (wideRestore slots width ((after index).getD [])).messages).head? = some id := by
  have saved := (save_reads_exact_bytes (probe_hit interned)).1
  rw [run_preserves_bytes later saved, Option.getD_some, wide_snapshot_roundtrip w layout fits senderFits]
  exact AriaScalarSnapshot.promoted_head slot w.messages id selected

/-- The generated switch tests the restored head. The sentinel cannot
    claim a positive declared ID even after a table lookup and promotion. -/
theorem restored_dispatch_uses_same_handler
    {Handler : Type} (handlers : Nat → Option Handler)
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot id : Nat} {handler : Handler}
    (layout : WellPacked w slots width)
    (fits : ∀ msg ∈ w.messages, msg < 4294967296)
    (senderFits : ∀ id ∈ w.senders, id < 4294967296)
    (interned : probe before (widePack w) (order (widePack w)) = some index)
    (later : InternRun order (writeBytes before (widePack w) index) after)
    (selected : w.messages[slot]? = some id) (nonempty : id ≠ 0)
    (registered : handlers id = some handler) :
    let queued := (AriaScalarSnapshot.promote slot
      (wideRestore slots width ((after index).getD [])).messages).headD 0
    (if queued = 0 then none else handlers queued) = some handler := by
  dsimp only
  have head := restored_dispatch_id layout fits senderFits interned later selected
  cases queue : AriaScalarSnapshot.promote slot
    (wideRestore slots width ((after index).getD [])).messages with
  | nil => simp [queue] at head
  | cons first rest =>
    have same : first = id := by simpa [queue] using head
    simp [same, nonempty, registered]

theorem wide_snapshot_size (w : Words) {slots width : Nat}
    (layout : WellPacked w slots width) :
    (widePack w).length = slots * (8 + width) + w.store.length := by
  have payloadLength := rows_encoded_length width w.payloads layout.2.2.2
  simp only [widePack, List.length_append, message_bytes_length, payloadLength,
    layout.1, layout.2.1, layout.2.2.1, Nat.mul_add]
  omega

/-- No actor owns this sender ID. It denotes a model-supplied message. -/
def initialSender : Nat := 4294967295

def resolveSender {Actor : Type} (registry : List Actor) (id : Nat) : Option Actor :=
  if id = initialSender then none else registry[id]?

theorem self_and_known_lookup {Actor : Type} (registry : List Actor)
    (id : Fin registry.length) (registryFits : registry.length ≤ initialSender) :
    let recovered := decode (encode id.val)
    recovered = id.val ∧ resolveSender registry recovered = some registry[id.val] := by
  dsimp only
  have below : id.val < initialSender := Nat.lt_of_lt_of_le id.isLt registryFits
  have fits : id.val < 4294967296 := Nat.lt_trans below (by decide)
  rw [decode_encode id.val fits]
  simp [resolveSender, Nat.ne_of_lt below, List.getElem?_eq_getElem id.isLt]

theorem initial_sender_roundtrip {Actor : Type} (registry : List Actor) :
    resolveSender registry (decode (encode initialSender)) = none := by
  rw [decode_encode initialSender (by decide)]
  simp [resolveSender]

/-- The selected sender survives the physical snapshot, table interning and
    promotion to the head of the dispatch queue. -/
theorem restored_dispatch_resolves_sender
    {Actor : Type} (registry : List Actor)
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot senderId : Nat}
    (layout : WellPacked w slots width)
    (fits : ∀ msg ∈ w.messages, msg < 4294967296)
    (senderFits : ∀ id ∈ w.senders, id < 4294967296)
    (interned : probe before (widePack w) (order (widePack w)) = some index)
    (later : InternRun order (writeBytes before (widePack w) index) after)
    (selected : w.senders[slot]? = some senderId) :
    ((AriaScalarSnapshot.promote slot
      (wideRestore slots width ((after index).getD [])).senders).head?).bind
        (resolveSender registry) = resolveSender registry senderId := by
  have saved := (save_reads_exact_bytes (probe_hit interned)).1
  rw [run_preserves_bytes later saved, Option.getD_some, wide_snapshot_roundtrip w layout fits senderFits]
  rw [AriaScalarSnapshot.promoted_head slot w.senders senderId selected]
  rfl

open AriaNativeCheckedFloatCast in
/-- Start with the widened physical snapshot, then recover an IEEE
    argument at a valid offset and check the destination cast. -/
theorem wide_restored_parameter_cast (target : Target) (format : Format)
    {order : List Nat → List Nat} {before after : Table}
    {w : Words} {slots width index slot offset : Nat} {row : List Nat}
    (layout : WellPacked w slots width)
    (fits : ∀ msg ∈ w.messages, msg < 4294967296)
    (senderFits : ∀ id ∈ w.senders, id < 4294967296)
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
  rw [run_preserves_bytes later saved, Option.getD_some, wide_snapshot_roundtrip w layout fits senderFits]
  have rowWidth := layout.2.2.2 row (List.mem_of_getElem? selected)
  refine ⟨row, selected, ?_, execute_for_matches_reference _ _⟩
  rw [List.length_drop, rowWidth]
  omega

#print axioms decode_encode
#print axioms wide_snapshot_roundtrip
#print axioms wide_snapshot_size
#print axioms wide_restored_parameter_cast
#print axioms restored_dispatch_uses_same_handler
#print axioms self_and_known_lookup
#print axioms initial_sender_roundtrip
#print axioms restored_dispatch_resolves_sender

open AriaNativeHandlerConformance AriaScalarSnapshot AriaScalarAst AriaScalarCppText

/-- Replay a checked scalar handler from the current physical queue snapshot,
    including any successful table insertions between saving and dispatch. -/
theorem accepted_wide_attempt_exact
    {source cpp actor handler : String} {names : Names} {typed : Body} {native : Statement}
    (accepted : AriaScalarRebecaSource.check source cpp actor handler names typed native = true)
    (saved : Words) (slots width slot : Nat)
    (layout : WellPacked saved slots width)
    (messageFits : ∀ id ∈ saved.messages, id < 4294967296)
    (senderFits : ∀ id ∈ saved.senders, id < 4294967296)
    (params fields : List Int) (selected : saved.payloads[slot]? = some (wordBytes (payload width params)))
    (store : saved.store = wordBytes (packInts fields))
    (fitsParams : ∀ v ∈ params, fitsInt v) (fitsFields : ∀ v ∈ fields, fitsInt v)
    {order : List Nat → List Nat} {before after : Table} {index : Nat}
    (interned : probe before (widePack saved) (order (widePack saved)) = some index)
    (later : InternRun order (writeBytes before (widePack saved) index) after) (out : AriaScalarAst.Result) :
    ∃ parsed, AriaScalarRebecaSource.parseHandler source actor handler = some (names, parsed) ∧
      (let restored := wideRestore slots width ((after index).getD [])
       let arguments := readInts params.length ((promote slot restored.payloads).headD [] |>.map Int.ofNat)
       let state := readInts fields.length (restored.store.map Int.ofNat)
       (∃ path, attempt (AriaScalarNative.compileBody (fun i => arguments[i]?.getD 0)
         native.lower (fun i => state[i]?.getD 0)) path = some out) ↔
         Executes (fun i => params[i]?.getD 0) parsed (fun i => fields[i]?.getD 0) out) := by
  have read := (save_reads_exact_bytes (probe_hit interned)).1
  let logical : Table := fun _ => some (pack saved)
  have logicalStored : SaveAt (pack saved) index logical logical := .reuse rfl
  obtain ⟨parsed, sourceParsed, exactOutcome⟩ :=
    accepted_saved_attempt_exact accepted saved slots width slot layout.1 layout.2.1
      layout.2.2.1 layout.2.2.2 params fields selected store fitsParams fitsFields
      logical logical index logicalStored out
  dsimp only [logical, Option.getD] at exactOutcome
  rw [stored_words_roundtrip saved slots width layout.1 layout.2.1 layout.2.2.1 layout.2.2.2]
    at exactOutcome
  refine ⟨parsed, sourceParsed, ?_⟩
  dsimp only
  rw [run_preserves_bytes later read, Option.getD_some,
    wide_snapshot_roundtrip saved layout messageFits senderFits]
  exact exactOutcome

#print axioms accepted_wide_attempt_exact

end AriaNativeMessageIds
