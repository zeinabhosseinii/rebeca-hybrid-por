import JournalReport

namespace ScopedChoice
open AriaProjection AriaReport AriaAutomaticFrames AriaPorSafety AriaCond
open AriaFaultAuditCertificate AriaFinitePor AriaTimedJournalProof

def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def c := (readProjected methods ast full online).get (by native_decide)
def order := (AriaWorklist.checkOrder ast full).get (by native_decide)

-- Check actual reductions and distinguish the two leaves of the same call.
-- The live observation is constant. Assertions and deadlocks remain distinct.
theorem counts : c.graphs.rows.length = 1 ∧ c.emitted.length = 7 ∧
    c.graphs.raw.length = 4 := by native_decide

theorem both : Path (Erase (step c.graphs.raw)) 0 (fault .assertion) ∧
    Path (Erase (step c.graphs.raw)) 0 (fault .deadlock) := by
  have paths : (0,1,2) ∈ c.graphs.raw ∧ (2,2,fault .assertion) ∈ c.graphs.raw ∧
      (2,2,6) ∈ c.graphs.raw ∧ (6,0,fault .deadlock) ∈ c.graphs.raw := by native_decide
  exact ⟨.cons ⟨1,paths.1⟩ (.cons ⟨2,paths.2.1⟩ (.refl _)),
    .cons ⟨1,paths.1⟩ (.cons ⟨2,paths.2.2.1⟩ (.cons ⟨0,paths.2.2.2⟩ (.refl _)))⟩

theorem reference_faults :
    Path (Erase (graph c.ref)) (.live 0) (.observed .assertion) ∧
    Path (Erase (graph c.ref)) (.live 0) (.observed .deadlock) := by
  have result := report (m := methods) (ast := ast) (base := full) (online := online)
    (c := c) (order := order) (Option.some_get _).symm (Option.some_get _).symm
    (by native_decide) (by native_decide) (by native_decide)
  have same := result.2.2.2.2
  exact ⟨(same .assertion).mpr both.1,(same .deadlock).mpr both.2⟩

-- Breaking a square, introducing a visible trial or dropping a fault must fail.
def first := c.graphs.rows.head (by native_decide)
example : ¬ Tables (c.graphs.full.erase (2,2,fault .assertion)) first := by native_decide
example : ¬ Tables c.graphs.full {first with targets := [fault .assertion]} := by native_decide
example : ¬ Data { c with graphs.raw := c.graphs.raw.erase (2,2,fault .assertion) } order :=
  by native_decide
example : (AriaWorklist.checkOrder ast
    (full.replace "FTTS_AUDIT ATTEMPT 1_0 1 0 1 0 fault assertion" "")).isNone = true :=
  by native_decide
-- In the exhaustive order, Probe can return before Peer. The retained
-- initial step moves Peer first, yet the same successful Probe event can
-- still be executed to reach the identical state 6.
theorem moved :
    ∃ u, (0,1,u) ∈ c.graphs.raw ∧ observe 0 = observe u ∧
      Omitted c.graphs.full [1] u [(2,observe 4)] 6 := by
  have tick : (⟨0,[1],[2]⟩ : AriaOnlineCommitCertificate.Row) ∈ c.graphs.rows := by native_decide
  have probe : (0,2,4) ∈ c.graphs.full := by native_decide
  have late : (4,1,6) ∈ c.graphs.full := by native_decide
  have path : Omitted c.graphs.full [1] 0 [(2,observe 4)] 4 :=
    .snoc .nil (by decide) probe
  exact (AriaReport.reorder (m := methods) (ast := ast) (base := full) (online := online)
    (c := c) (order := order) (Option.some_get _).symm (Option.some_get _).symm
    (by native_decide) (by native_decide) (by native_decide) tick path (by decide) late).2

example : (audit methods ast full (online.replace "POR_COMMIT " "DROPPED ")).isNone = true :=
  by native_decide
end ScopedChoice
