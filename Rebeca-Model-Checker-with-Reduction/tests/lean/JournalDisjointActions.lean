import TimedJournalProof

namespace AriaJournalDisjointActions

open AriaCond (Path)
open AriaPorSafety AriaTimedJournalProof

variable {L R A B : Type}

abbrev Local (Store Action : Type) := Store → Action → Outcome Store → Prop
abbrev Node (L R : Type) := Vertex (L × R)

/-- An actor region contains both its state and the queues it can access.
    The two local relations can be nondeterministic and can report faults. -/
inductive Step (left : Local L A) (right : Local R B) :
    Transition (Node L R) (A ⊕ B) where
  | leftAdvance {l r a l'} : left l a (.advance l') →
      Step left right (.live (l, r)) (.inl a) (.live (l', r))
  | leftFault {l r a reason} : left l a (.fault reason) →
      Step left right (.live (l, r)) (.inl a) (.observed reason)
  | rightAdvance {l r b r'} : right r b (.advance r') →
      Step left right (.live (l, r)) (.inr b) (.live (l, r'))
  | rightFault {l r b reason} : right r b (.fault reason) →
      Step left right (.live (l, r)) (.inr b) (.observed reason)

theorem disjoint_actions_commute
    {left : Local L A} {right : Local R B} {l l' : L} {r r' : R} {a : A} {b : B}
    (lstep : left l a (.advance l')) (rstep : right r b (.advance r')) :
    (Step left right (.live (l, r)) (.inl a) (.live (l', r)) ∧
     Step left right (.live (l', r)) (.inr b) (.live (l', r'))) ∧
    (Step left right (.live (l, r)) (.inr b) (.live (l, r')) ∧
     Step left right (.live (l, r')) (.inl a) (.live (l', r'))) :=
  ⟨⟨.leftAdvance lstep, .rightAdvance rstep⟩, ⟨.rightAdvance rstep, .leftAdvance lstep⟩⟩

/-- A normal selected move does not change any observation of the omitted
    region. Its fault transitions are separately visible. -/
theorem selected_preserves_right_view
    {left : Local L A} {right : Local R B} {before after : L × R} {action : A}
    (edge : Step left right (.live before) (.inl action) (.live after))
    (observe : R → V) : observe before.2 = observe after.2 := by
  cases edge
  rfl

private theorem terminal_has_no_steps
    {left : Local L A} {right : Local R B} {reason : Failure} {finish : Node L R} {n : Nat}
    (trace : Trace (Step left right) n (.observed reason) finish) :
    finish = .observed reason := by
  cases trace with
  | refl => rfl
  | cons edge => cases edge

/-- If the left region has a normal move, every fault witness admits a
    replay beginning with a left action. A terminating fault is handled
    before reaching its terminal vertex rather than requiring an
    enabled action on the terminal vertex itself. -/
theorem left_first_fault_witness
    {left : Local L A} {right : Local R B} {source finish : Node L R} {n : Nat}
    (trace : Trace (Step left right) n source finish) (category : Failure → Prop) :
    ∀ l r, source = .live (l, r) → (∃ a l', left l a (.advance l')) →
      bad category finish →
      ∃ (a : A) (next : Node L R), Step left right source (.inl a) next ∧
        ∃ m ≤ n, ∃ target, Trace (Step left right) m next target ∧ bad category target := by
  induction trace with
  | refl s =>
    intro l r live _ fault
    subst s
    exact False.elim fault
  | @cons n source middle finish action first rest ih =>
    intro l r live normal fault
    subst source
    cases first with
    | leftAdvance effect =>
      exact ⟨_, _, .leftAdvance effect, n, Nat.le_succ _, finish, rest, fault⟩
    | leftFault effect =>
      exact ⟨_, _, .leftFault effect, n, Nat.le_succ _, finish, rest, fault⟩
    | rightAdvance effect =>
      obtain ⟨a, next, chosen, m, bound, target, suffix, found⟩ := ih _ _ rfl normal fault
      cases chosen with
      | leftAdvance leftEffect =>
        exact ⟨a, _, .leftAdvance leftEffect, m + 1, Nat.succ_le_succ bound,
          target, .cons (.rightAdvance effect) suffix, found⟩
      | leftFault leftEffect =>
        exact ⟨a, _, .leftFault leftEffect, m, Nat.le_trans bound (Nat.le_succ _),
          target, suffix, found⟩
    | rightFault effect =>
      obtain ⟨a, l', leftEffect⟩ := normal
      have terminal := terminal_has_no_steps rest
      subst finish
      exact ⟨a, _, .leftAdvance leftEffect, 1, Nat.succ_le_succ (Nat.zero_le _),
        _, .cons (.rightFault effect) (.refl _), fault⟩

/-- Retaining a disjoint actor region preserves every fault category if
    it has a normal dispatch and retains all its alternatives. Other
    states receive a full expansion. A rank rules out partial cycles. -/
theorem disjoint_policy_preserves_faults
    (left : Local L A) (right : Local R B)
    (reduced : Transition (Node L R) (A ⊕ B)) (rank : Node L R → Nat) (ceiling : Nat)
    (bounded : ∀ s, rank s ≤ ceiling)
    (legal : ∀ {s a t}, reduced s a t → Step left right s a t)
    (choices : ∀ l r,
      (∀ a t, Step left right (.live (l, r)) a t → reduced (.live (l, r)) a t) ∨
      ((∃ a l', left l a (.advance l')) ∧
        (∀ a t, Step left right (.live (l, r)) (.inl a) t →
          reduced (.live (l, r)) (.inl a) t ∧ rank t < rank (.live (l, r)))))
    (category : Failure → Prop) (initial : Node L R) :
    (∃ t, Path (Erase (Step left right)) initial t ∧ bad category t) ↔
      ∃ t, Path (Erase reduced) initial t ∧ bad category t := by
  have policy : ReplayPolicy (Step left right) reduced (bad category) := by
    refine ⟨legal, rank, ceiling, bounded, ?_⟩
    intro source
    cases source with
    | observed reason => exact Or.inl (fun _ _ impossible => by cases impossible)
    | live config =>
      obtain ⟨l, r⟩ := config
      rcases choices l r with complete | ⟨normal, retained⟩
      · exact Or.inl complete
      · apply Or.inr
        intro _ _ trace found
        obtain ⟨a, next, step, m, bound, target, suffix, fault⟩ :=
          left_first_fault_witness trace category l r rfl normal found
        have emitted := retained a next step
        exact ⟨.inl a, next, emitted.1, emitted.2, m, bound, target, suffix, fault⟩
  constructor
  · intro ⟨t, path, fault⟩
    obtain ⟨_, trace⟩ := path_has_trace path
    exact replay_policy_reaches_error policy trace fault
  · intro ⟨t, path, fault⟩
    refine ⟨t, ?_, fault⟩
    clear fault
    induction path with
    | refl => exact .refl _
    | cons edge _ ih =>
      obtain ⟨action, emitted⟩ := edge
      exact .cons ⟨action, legal emitted⟩ ih

#print axioms disjoint_actions_commute
#print axioms left_first_fault_witness
#print axioms disjoint_policy_preserves_faults

end AriaJournalDisjointActions
