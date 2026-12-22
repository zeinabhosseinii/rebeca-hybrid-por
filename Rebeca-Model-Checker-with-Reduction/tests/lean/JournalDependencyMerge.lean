namespace AriaJournalDependencyMerge

/-- A missing dependency claim is treated as dependent for real actions.
    An explicit independence claim must agree with both AST directions. -/
def dependent (forward reverse : Bool) (imported : Option Bool) : Bool :=
  imported.getD true || forward || reverse

theorem independent_iff (forward reverse : Bool) (imported : Option Bool) :
    dependent forward reverse imported = false ↔
      imported = some false ∧ forward = false ∧ reverse = false := by
  cases imported with
  | none => simp [dependent]
  | some claim => cases claim <;> cases forward <;> cases reverse <;> decide

theorem ast_dependencies_preserved (forward reverse : Bool) (imported : Option Bool)
    (ast : forward = true ∨ reverse = true) :
    dependent forward reverse imported = true := by
  cases imported <;> cases forward <;> cases reverse <;> simp_all [dependent]

/-- For a candidate, the merge may reject more pairs than the AST rule.
    This theorem also covers the transposed direction of the AST matrix. -/
theorem merged_candidate_has_no_ast_blocker (blockers : List (Bool × Bool × Option Bool))
    (allowed : blockers.all (fun (forward, reverse, imported) =>
      !dependent forward reverse imported) = true)
    (pair : Bool × Bool × Option Bool) (pending : pair ∈ blockers) :
    pair.1 = false ∧ pair.2.1 = false := by
  have certified := List.all_eq_true.mp allowed pair pending
  have noDependency : dependent pair.1 pair.2.1 pair.2.2 = false := by simpa using certified
  exact ((independent_iff _ _ _).mp noDependency).2

#print axioms independent_iff
#print axioms merged_candidate_has_no_ast_blocker

end AriaJournalDependencyMerge
