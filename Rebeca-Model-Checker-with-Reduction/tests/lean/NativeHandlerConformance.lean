import NativeDynamicReplay
import ScalarIntegerRanges

namespace AriaNativeHandlerConformance

open AriaUntimedReplay AriaNativeDynamicReplay AriaNativeRuntimeInvariants

/-- Read the choice at the next depth, or create the first cursor after
    the saved prefix. Each remaining index belongs to a later visit. -/
def attempt (tree : Tree α) (saved : List Cursor) : Option α :=
  match tree with
  | .leaf value => some value
  | .choices branches =>
    let index := saved.head?.elim 0 Cursor.index
    if valid : index < branches.length then
      attempt branches[index] saved.tail
    else none
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem valid)
  simp_wf
  change sizeOf branches[index] < 1 + sizeOf branches
  omega

private theorem branch_at (before after : List α) (branch : α) :
    (before ++ branch :: after)[before.length]'(by simp) = branch := by
  induction before with
  | nil => rfl
  | cons first rest ih => exact ih

/-- The modeled runtime follows the selected path all the way to its
    leaf. Reaching a leaf ignores cursor entries left after that leaf. -/
theorem attempt_follows_visit {tree : Tree α} {path : List Cursor} {value : α}
    {frames : List (ChoiceFrame α)} (visit : Visit tree path value frames)
    (unused : List Cursor) : attempt tree (path ++ unused) = some value := by
  induction visit with
  | leaf => simp [attempt]
  | @choose chosen indices value inner earlier siblings visited ih =>
    have inside : earlier.length < (earlier ++ chosen :: siblings).length := by simp
    simp only [attempt, List.cons_append, List.head?_cons, Option.elim_some, List.tail_cons]
    rw [dif_pos inside, branch_at]
    exact ih

theorem attempt_reaches {tree : Tree α} {path : List Cursor} {value : α}
    (observed : attempt tree path = some value) : Reaches tree value := by
  have go (size : Nat) : ∀ plan : Tree α, sizeOf plan = size →
      ∀ cursors, attempt plan cursors = some value → Reaches plan value := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro plan measured cursors result
      cases plan with
      | leaf out =>
        rw [attempt, Option.some.injEq] at result
        subst out
        exact .leaf
      | choices branches =>
        rw [attempt] at result
        split at result
        · rename_i inside
          have child := List.getElem_mem inside
          have bound := List.sizeOf_lt_of_mem child
          have smaller : sizeOf (branches[(cursors.head?.elim 0 Cursor.index)]'inside) < size := by
            rw [← measured, Tree.choices.sizeOf_spec]
            exact Nat.lt_trans bound (by omega)
          exact .choose child (ih _ smaller _ rfl _ result)
        · cases result
  exact go _ tree rfl path observed

theorem every_leaf_has_visit {tree : Tree α} {value : α} (reached : Reaches tree value) :
    ∃ path frames, Visit tree path value frames := by
  induction reached with
  | leaf => exact ⟨[], [], .leaf _⟩
  | choose member _ ih =>
    obtain ⟨earlier, siblings, split⟩ := List.append_of_mem member
    obtain ⟨path, frames, visit⟩ := ih
    subst_vars
    exact ⟨_, _, .choose earlier siblings visit⟩

theorem attempt_outcomes_exact (tree : Tree α) (value : α) :
    (∃ path, attempt tree path = some value) ↔ value ∈ replay tree := by
  rw [replay_exact]
  constructor
  · rintro ⟨_, ran⟩
    exact attempt_reaches ran
  · intro reachable
    obtain ⟨path, _, visit⟩ := every_leaf_has_visit reachable
    exact ⟨path, by simpa using attempt_follows_visit visit []⟩

/-- Combine the independently checked scalar source and C++ body with
    replay. This theorem quantifies over all parameter and field values
    covered by the validated arithmetic ranges. -/
theorem checked_scalar_attempt_legal
    {source cpp actor handler : String} {names : AriaScalarCppText.Names}
    {typed parsed : AriaScalarAst.Body} {native : AriaScalarCppText.Statement}
    (checked : AriaScalarRebecaSource.check source cpp actor handler names typed native = true)
    (sourceBody : AriaScalarRebecaSource.parseHandler source actor handler = some (names, parsed))
    {params fields final : AriaScalarIntegerRanges.Bounds}
    (ranges : AriaScalarIntegerRanges.inferBody params parsed fields = some final)
    {args : AriaScalarAst.Arguments} {store : AriaScalarAst.Store}
    (arguments : AriaScalarIntegerRanges.Covers params args)
    (state : AriaScalarIntegerRanges.Covers fields store)
    {path : List Cursor} {out : AriaScalarAst.Result}
    (observed : attempt (AriaScalarNative.compileBody args native.lower store) path = some out) :
    AriaScalarAst.Executes args parsed store out ∧ out ≠ .rejected := by
  have reference := (attempt_outcomes_exact _ _).mp ⟨path, observed⟩
  have lowered := (AriaScalarNative.scalar_replay_exact _ _ _ _).mp reference
  obtain ⟨other, found, same⟩ := AriaScalarRebecaSource.accepted_source_run checked args store
  have identified : other = parsed := congrArg Prod.snd (Option.some.inj (found.symm.trans sourceBody))
  subst other
  have legal : AriaScalarAst.Executes args parsed store out := by
    rw [← AriaScalarAst.scalar_body_exact, same, AriaScalarAst.scalar_body_exact]
    exact lowered
  refine ⟨legal, ?_⟩
  rintro rfl
  exact AriaScalarIntegerRanges.checked_handler_no_rejection ranges arguments state legal

open AriaLocalSviStorage AriaScalarSnapshot AriaScalarAst AriaScalarCppText

/-- Connect the selected queue row and recovered fields through a
    complete checked scalar handler to the source semantics. -/
theorem accepted_saved_attempt_exact
    {source cpp actor handler : String} {names : Names} {typed : Body} {native : Statement}
    (accepted : AriaScalarRebecaSource.check source cpp actor handler names typed native = true)
    (saved : Words) (slots width slot : Nat)
    (messages : saved.messages.length = slots) (senders : saved.senders.length = slots)
    (payloads : saved.payloads.length = slots)
    (fixed : ∀ row ∈ saved.payloads, row.length = width)
    (params fields : List Int) (selected : saved.payloads[slot]? = some (wordBytes (payload width params)))
    (store : saved.store = wordBytes (packInts fields))
    (fitsParams : ∀ v ∈ params, fitsInt v) (fitsFields : ∀ v ∈ fields, fitsInt v)
    (table tableAfter : Table) (index : Nat)
    (stored : SaveAt (pack saved) index table tableAfter) (out : AriaScalarAst.Result) :
    ∃ parsed, AriaScalarRebecaSource.parseHandler source actor handler = some (names, parsed) ∧
      (let restored := restore slots width ((tableAfter index).getD [])
       let arguments := readInts params.length ((promote slot restored.payloads).headD [] |>.map Int.ofNat)
       let state := readInts fields.length (restored.store.map Int.ofNat)
       (∃ path, attempt (AriaScalarNative.compileBody (fun i => arguments[i]?.getD 0)
         native.lower (fun i => state[i]?.getD 0)) path = some out) ↔
         Executes (fun i => params[i]?.getD 0) parsed (fun i => fields[i]?.getD 0) out) := by
  obtain ⟨parsed, checked, exactOutcome⟩ :=
    AriaScalarRebecaSource.accepted_restored_source_exact accepted saved slots width slot
      messages senders payloads fixed params fields selected store fitsParams fitsFields
      table tableAfter index stored out
  exact ⟨parsed, checked, (attempt_outcomes_exact _ _).trans exactOutcome⟩

end AriaNativeHandlerConformance

namespace AriaNativeLayoutConformance

/-- One allocated payload row must fit handlers declared at every
    ancestor, including those inherited without overriding them. -/
def rowWidth : List (List Nat) → Nat
  | [] => 0
  | own :: parents => max (own.foldr max 0) (rowWidth parents)

private theorem fold_max_bounds {width : Nat} {widths : List Nat} (present : width ∈ widths) :
    width ≤ widths.foldr max 0 := by
  induction widths with
  | nil => simp at present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | tail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

theorem inherited_handler_fits {classes : List (List Nat)} {owner : List Nat} {bytes : Nat}
    (classPresent : owner ∈ classes) (handlerPresent : bytes ∈ owner) :
    bytes ≤ rowWidth classes := by
  induction classes with
  | nil => simp at classPresent
  | cons own parents ih =>
    rcases List.mem_cons.mp classPresent with rfl | ancestor
    · exact Nat.le_trans (fold_max_bounds handlerPresent) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih ancestor) (Nat.le_max_right _ _)

structure Layout where
  slots : Nat
  payloadWidth : Nat
  stateWidth : Nat

def Layout.payloadStart (l : Layout) (slot : Nat) : Nat :=
  8 * l.slots + slot * l.payloadWidth

def Layout.stateStart (l : Layout) : Nat :=
  l.payloadStart l.slots

def Layout.capacity (l : Layout) : Nat :=
  l.stateStart + l.stateWidth

theorem memory_offsets {l : Layout} {slot field width : Nat}
    (active : slot < l.slots) (fits : field + width ≤ l.payloadWidth) :
    4 * slot + 4 ≤ 4 * l.slots ∧ 4 * l.slots + 4 * slot + 4 ≤ 8 * l.slots ∧
      l.payloadStart slot + field + width ≤ l.stateStart := by
  have rows : (slot + 1) * l.payloadWidth ≤ l.slots * l.payloadWidth :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at rows
  simp only [Layout.capacity, Layout.stateStart, Layout.payloadStart]
  omega

/-- Whenever the checked allocator accepts the cell count and widths, all
    four bytes of both ID columns and the entire selected payload field
    fit in a nonnegative signed 32-bit cursor. -/
theorem active_slot_cursors_fit {l : Layout} {slot field width : Nat}
    (active : slot < l.slots) (fieldFits : field + width ≤ l.payloadWidth)
    (allocated : l.capacity ≤ 2147483647) :
    4 * slot + 4 ≤ 2147483647 ∧
      4 * l.slots + 4 * slot + 4 ≤ 2147483647 ∧
      l.payloadStart slot + field + width ≤ 2147483647 := by
  obtain ⟨messageBound, senderBound, payloadBound⟩ := memory_offsets active fieldFits
  simp only [Layout.capacity, Layout.stateStart, Layout.payloadStart] at allocated payloadBound ⊢
  omega

theorem state_field_access {l : Layout} {field width : Nat}
    (fits : field + width ≤ l.stateWidth) :
    l.stateStart + field + width ≤ l.capacity := by
  simp only [Layout.capacity]
  omega

theorem inherited_payload_access {l : Layout} {classes : List (List Nat)} {owner : List Nat}
    {slot width : Nat} (allocated : l.payloadWidth = rowWidth classes)
    (active : slot < l.slots) (classPresent : owner ∈ classes) (handlerPresent : width ∈ owner) :
    l.payloadStart slot + width ≤ l.capacity := by
  have fits := inherited_handler_fits classPresent handlerPresent
  rw [← allocated] at fits
  have boundary := (memory_offsets (field := 0) active (by simpa using fits)).2.2
  simp only [Nat.add_zero] at boundary
  exact Nat.le_trans boundary (Nat.le_add_right _ _)

/-- Exact ordinary-scalar field copier expected from the generator.
    Lexing is shared with the handler-body checker. -/
def fieldMethod (actor : String) (fields : List String) (write : Bool) : List String :=
  let name := if write then "marshalVariablesToArray" else "unmarshalVariablesFromArray"
  let index := if write then "marshalIndex" else "index"
  let cells := fields.flatMap fun field =>
    let array := ["&", "array", "[", index, "]"]
    let value := ["&", "_ref_" ++ field]
    ["memcpy", "("] ++ (if write then array ++ [","] ++ value else value ++ [","] ++ array) ++
      [",", "(", "1", "*", "INT_SIZE", ")", ")", ";",
       index, "+", "=", "(", "1", "*", "INT_SIZE", ")", ";"]
  ["void", actor ++ "Actor", "::", name, "(", "byte", "*", "array", ")", "{",
   "int", index, "=", "0", ";"] ++ cells ++ ["}"]

private def containsMethod (expected : List String) (tokens : List String) : Bool :=
  match tokens with
  | [] => false
  | first :: rest =>
    expected == (first :: rest).take expected.length || containsMethod expected rest

private theorem found_range {expected tokens : List String}
    (found : containsMethod expected tokens = true) :
    ∃ start stop, tokens = start ++ expected ++ stop := by
  induction tokens with
  | nil => simp [containsMethod] at found
  | cons first rest ih =>
    simp only [containsMethod, Bool.or_eq_true] at found
    rcases found with exactHere | later
    · have same := beq_iff_eq.mp exactHere
      refine ⟨[], (first :: rest).drop expected.length, ?_⟩
      change first :: rest = expected ++ (first :: rest).drop expected.length
      calc
        first :: rest = (first :: rest).take expected.length ++
            (first :: rest).drop expected.length := (List.take_append_drop _ _).symm
        _ = _ := congrArg (fun front => front ++ (first :: rest).drop expected.length) same.symm
    · obtain ⟨start, stop, split⟩ := ih later
      exact ⟨first :: start, stop, congrArg (List.cons first) split⟩

def checkFieldCodecs (source actor : String) (fields : List String) : Bool :=
  match AriaScalarCppText.lex source with
  | none => false
  | some tokens =>
    containsMethod (fieldMethod actor fields true) tokens &&
    containsMethod (fieldMethod actor fields false) tokens

theorem checked_field_codec_segments {source actor : String} {fields : List String}
    (accepted : checkFieldCodecs source actor fields = true) :
    ∃ tokens, AriaScalarCppText.lex source = some tokens ∧
      ∀ write : Bool, ∃ start stop, tokens = start ++ fieldMethod actor fields write ++ stop := by
  cases lexed : AriaScalarCppText.lex source with
  | none => simp [checkFieldCodecs, lexed] at accepted
  | some tokens =>
    have both : containsMethod (fieldMethod actor fields true) tokens = true ∧
        containsMethod (fieldMethod actor fields false) tokens = true := by
      simpa only [checkFieldCodecs, lexed, Bool.and_eq_true] using accepted
    refine ⟨tokens, rfl, ?_⟩
    intro write
    cases write
    · exact found_range both.2
    · exact found_range both.1

/-- The nested byte ranges address the real fixed-width scalar fields
    in the model of the checked memcpy statements. -/
theorem checked_scalar_field_access (l : Layout) (fieldCount i : Nat)
    (slotsFit : l.stateWidth = 4 * fieldCount) (declared : i < fieldCount) :
    l.stateStart + 4 * i + 4 ≤ l.capacity := by
  apply state_field_access
  omega

/-- Literal acceptance does not itself imply defined signed arithmetic. -/
theorem signed_boundary_rejected :
    let expr : AriaScalarAst.Expr := .add (.literal 2147483647) (.literal 1)
    expr.evaluate (fun _ => 0) (fun _ => 0) = [none] := by decide

/-- The low eight bits used by the former native message column. -/
def storedMessageId (id : Nat) : UInt8 := UInt8.ofNat id

theorem bounded_message_id_preserved {id : Nat} (fits : id < 256) :
    (storedMessageId id).toNat = id := by
  simp [storedMessageId, Nat.mod_eq_of_lt fits]

/-- The former one-byte column confused handler ID 256 with the empty marker. -/
theorem message_id_256_collides_with_empty :
    storedMessageId 256 = storedMessageId 0 ∧ (256 : Nat) ≠ 0 := by
  decide

#print axioms inherited_payload_access
#print axioms checked_field_codec_segments
#print axioms AriaNativeHandlerConformance.attempt_follows_visit
#print axioms AriaNativeHandlerConformance.attempt_outcomes_exact
#print axioms AriaNativeHandlerConformance.checked_scalar_attempt_legal
#print axioms AriaNativeHandlerConformance.accepted_saved_attempt_exact

end AriaNativeLayoutConformance
