import JournalCommitRank
namespace CastCommit
open AriaCommitRank AriaProjection AriaLocalEvidence AriaAutomaticFrames AriaFaultAuditCertificate
open AriaJournalFaultAwareAudit AriaPorSafety AriaFinitePor AriaCond AriaTimedJournalProof AriaOnlineCommitCertificate

def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def observe : Nat → Nat := fun _ => 0
def parsed := readProjected methods ast full online
def c := parsed.get (by native_decide)
theorem parsed_eq : readProjected methods ast full online = some c := (Option.some_get _).symm
theorem scans : ∃ covers, AriaCycleProducer.Commits [] c.graphs.rows covers :=
  replay_scans (by native_decide)
theorem published : AriaPublication.check ast full online = true := by native_decide
theorem matches_reference : Matches c observe := by native_decide
theorem accepted : (certify methods ast full online observe).isSome = true :=
  scans_certify parsed_eq published scans.choose_spec matches_reference

-- The full trace can raise the receiver fault immediately after start.
-- At the corresponding state the scheduler postpones request in favor
-- of independent ticks. The assertion is still reachable after both ticks.
theorem reduced : c.graphs.rows.length = 3 ∧ c.emitted.length = 16 ∧
    c.graphs.raw.length = 13 ∧ (2,4,fault .assertion) ∉ c.graphs.raw := by native_decide
theorem early : Path (Erase (step c.emitted)) 0 (fault .assertion) := by
  have edges : (0,1,2) ∈ c.emitted ∧ (2,4,fault .assertion) ∈ c.emitted := by native_decide
  exact .cons ⟨1, edges.1⟩ (.cons ⟨4, edges.2⟩ (.refl _))
theorem delayed : Path (Erase (step c.graphs.raw)) 0 (fault .assertion) := by
  have edges : (0,1,2) ∈ c.graphs.raw ∧ (2,2,8) ∈ c.graphs.raw ∧
      (8,3,14) ∈ c.graphs.raw ∧ (14,4,fault .assertion) ∈ c.graphs.raw := by native_decide
  exact .cons ⟨1, edges.1⟩ (.cons ⟨2, edges.2.1⟩
    (.cons ⟨3, edges.2.2.1⟩ (.cons ⟨4, edges.2.2.2⟩ (.refl _))))

theorem preserved :
    (∀ r ∈ c.graphs.rows, CommitValid c.graphs.full c.graphs.raw observe c.graphs.rank r) ∧
    ∀ bad : Nat → Prop,
      (∃ t, Path (Erase (graph c.ref)) (.live 0) t ∧ bad (view observe (encode t))) ↔
      (∃ t, Path (Erase (step c.graphs.raw)) 0 t ∧ bad (view observe t)) :=
  scans_preserve parsed_eq published scans.choose_spec matches_reference

-- Closing the existing partial path back to its origin must fail.
example : replay [] (c.graphs.rows ++ [⟨14,[1],[2]⟩]) = false := by native_decide
end CastCommit
