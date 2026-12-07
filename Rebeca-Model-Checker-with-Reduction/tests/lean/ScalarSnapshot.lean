import ScalarNativeRefinement
import ArgumentBridge

namespace AriaScalarSnapshot

open AriaArgumentBridge

def intBytes (value : Int) : List Int :=
  let word := encode value
  [word.low, word.midLow, word.midHigh, word.high]

def readInt : List Int → Int
  | low :: midLow :: midHigh :: high :: _ => signed ⟨low, midLow, midHigh, high⟩
  | _ => 0

def fitsInt (value : Int) : Prop :=
  -2147483648 ≤ value ∧ value < 2147483648

def packInts (values : List Int) : List Int := values.flatMap intBytes

/-- Scalar memcpy reads four bytes and increments the offset by four.
    A trailing column or row padding does not affect the decoded values. -/
def readInts (count : Nat) (bytes : List Int) : List Int :=
  match count with
  | 0 => []
  | next + 1 => readInt bytes :: readInts next (bytes.drop 4)

theorem read_packed_int (value : Int) (rest : List Int) (fits : fitsInt value) :
    readInt (intBytes value ++ rest) = value :=
  signed_encode value fits.1 fits.2

theorem read_packed_ints (values : List Int) (trailing : List Int)
    (fits : ∀ value ∈ values, fitsInt value) :
    readInts values.length (packInts values ++ trailing) = values := by
  induction values with
  | nil => rfl
  | cons value more ih =>
    have headFits := fits value (by simp)
    have tailFits : ∀ v ∈ more, fitsInt v := fun v h => fits v (by simp [h])
    simp only [packInts, List.flatMap_cons, List.append_assoc, List.length_cons, readInts]
    rw [read_packed_int _ _ headFits]
    have dropBytes : (intBytes value ++ (more.flatMap intBytes ++ trailing)).drop 4 =
        more.flatMap intBytes ++ trailing := by
      simp [intBytes]
    rw [dropBytes]
    exact congrArg (List.cons value) (ih tailFits)

theorem packedInts_length (values : List Int) : (packInts values).length = values.length * 4 := by
  induction values with
  | nil => rfl
  | cons v rest ih =>
    simp only [packInts, List.flatMap_cons, List.length_append, List.length_cons]
    change 4 + (packInts rest).length = (rest.length + 1) * 4
    omega

def payload (width : Nat) (args : List Int) : List Int :=
  packInts args ++ List.replicate (width - (packInts args).length) 0

theorem payload_length (width : Nat) (args : List Int) (fits : args.length * 4 ≤ width) :
    (payload width args).length = width := by
  simp [payload, packedInts_length, Nat.add_sub_of_le fits]

theorem read_payload (width : Nat) (args : List Int) (fits : ∀ v ∈ args, fitsInt v) :
    readInts args.length (payload width args) = args :=
  read_packed_ints _ _ fits

def wordBytes (bytes : List Int) : List Nat := bytes.map Int.toNat

theorem natural_bytes_lossless (value : Int) (rest : List Nat) :
    (wordBytes (intBytes value) ++ rest).map Int.ofNat =
      intBytes value ++ rest.map Int.ofNat := by
  have limits := encoded_bytes_in_range value
  change (0 ≤ (encode value).low ∧ (encode value).low < 256) ∧
    (0 ≤ (encode value).midLow ∧ (encode value).midLow < 256) ∧
    (0 ≤ (encode value).midHigh ∧ (encode value).midHigh < 256) ∧
    (0 ≤ (encode value).high ∧ (encode value).high < 256) at limits
  simp only [wordBytes, List.map_append, intBytes, List.map_cons, List.map_nil]
  change [((encode value).low.toNat : Int), ((encode value).midLow.toNat : Int),
    ((encode value).midHigh.toNat : Int), ((encode value).high.toNat : Int)] ++
    rest.map Int.ofNat = _
  rw [Int.toNat_of_nonneg limits.1.1, Int.toNat_of_nonneg limits.2.1.1,
    Int.toNat_of_nonneg limits.2.2.1.1, Int.toNat_of_nonneg limits.2.2.2.1]

theorem store_bytes_lossless (values : List Int) (tail : List Nat) :
    (wordBytes (packInts values) ++ tail).map Int.ofNat =
      packInts values ++ tail.map Int.ofNat := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    change (wordBytes (intBytes value ++ packInts rest) ++ tail).map Int.ofNat = _
    rw [show wordBytes (intBytes value ++ packInts rest) =
        wordBytes (intBytes value) ++ wordBytes (packInts rest) by simp [wordBytes]]
    rw [List.append_assoc, natural_bytes_lossless, ih]
    rfl

theorem queue_words_decode (width : Nat) (args : List Int)
    (fits : ∀ v ∈ args, fitsInt v) :
    readInts args.length ((wordBytes (payload width args)).map Int.ofNat) = args := by
  unfold payload wordBytes
  rw [List.map_append]
  change readInts args.length ((wordBytes (packInts args) ++
    wordBytes (List.replicate (width - (packInts args).length) 0)).map Int.ofNat) = args
  rw [store_bytes_lossless, read_packed_ints _ _ fits]

/-- The selected row moves left by adjacent swaps. The remaining rows
    retain their order. The same swaps apply to the message and sender columns. -/
def promote : Nat → List α → List α
  | 0, rows => rows
  | _ + 1, [] => []
  | i + 1, first :: rest =>
    match promote i rest with
    | [] => [first]
    | row :: remaining => row :: first :: remaining

theorem promoted_head (slot : Nat) (rows : List α) (value : α)
    (selected : rows[slot]? = some value) :
    (promote slot rows).head? = some value := by
  induction slot generalizing rows with
  | zero => cases rows <;> exact selected
  | succ slot ih =>
    cases rows with
    | nil => simp at selected
    | cons first rest =>
      have chosen := ih rest (by simpa using selected)
      cases h : promote slot rest with
      | nil => simp [h] at chosen
      | cons row remaining => simpa [promote, h] using chosen

open AriaLocalSviStorage AriaScalarAst AriaScalarNative AriaUntimedReplay

/-- A successful native lookup provides the exact immutable byte vector.
    This composes the queue-column parser, signed reads and scalar replay.
    The parameter row can start at any selected queue index. -/
theorem restored_slot_replay_exact
    (body : Body) (source : Words) (slots width slot : Nat)
    (messages : source.messages.length = slots) (senders : source.senders.length = slots)
    (payloads : source.payloads.length = slots)
    (fixed : ∀ row ∈ source.payloads, row.length = width)
    (params fields : List Int) (selected : source.payloads[slot]? = some (wordBytes (payload width params)))
    (store : source.store = wordBytes (packInts fields))
    (fitsParams : ∀ v ∈ params, fitsInt v) (fitsFields : ∀ v ∈ fields, fitsInt v)
    (table tableAfter : Table) (index : Nat)
    (stored : SaveAt (pack source) index table tableAfter) (out : AriaScalarAst.Result) :
    let bytes := (tableAfter index).getD []
    let restored := restore slots width bytes
    let restoredParams := readInts params.length ((promote slot restored.payloads).headD [] |>.map Int.ofNat)
    let restoredFields := readInts fields.length (restored.store.map Int.ofNat)
    out ∈ replay (compileBody (fun i => restoredParams[i]?.getD 0) body
      (fun i => restoredFields[i]?.getD 0)) ↔
      Executes (fun i => params[i]?.getD 0) body (fun i => fields[i]?.getD 0) out := by
  have read := (save_reads_exact_bytes stored).1
  have found := promoted_head slot source.payloads _ selected
  have headRow : (promote slot source.payloads).headD [] = wordBytes (payload width params) := by
    cases rows : promote slot source.payloads with
    | nil => simp [rows] at found
    | cons row rest => simpa [rows] using found
  have fieldsDecoded : readInts fields.length (source.store.map Int.ofNat) = fields := by
    rw [store]
    have decoded := store_bytes_lossless fields []
    simp only [List.append_nil, List.map_nil] at decoded
    rw [decoded]
    simpa using read_packed_ints fields [] fitsFields
  dsimp only
  rw [read, Option.getD_some, stored_words_roundtrip source slots width messages senders payloads fixed,
    headRow, queue_words_decode _ _ fitsParams, fieldsDecoded]
  exact scalar_replay_exact _ _ _ _

#print axioms read_packed_ints
#print axioms restored_slot_replay_exact

end AriaScalarSnapshot
