import JournalQueueProducer

-- A second route to acceptance. Derive the queue and row invariants from
-- the actual log, without using the verdict of audit or checkOrder.
namespace QueueTest
open AriaProjection AriaQueueProducer AriaNativeReplay AriaScopes AriaWorklist
open AriaJournalJavaArraySend AriaFaultAuditCertificate AriaTimedJournalProof
open AriaFinitePor AriaLocalEvidence AriaReport AriaCond AriaPorSafety

def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def base := include_str "full.scoped"
def online := include_str "online.scoped"
def budget := rowBudget (trace base)
def ref := (model ast budget).get (by native_decide)
theorem built : model ast budget = some ref := (Option.some_get _).symm
def widths := (branchWidths ast budget).get (widths_total built)
def graphEdges := edgesOf ref.1 ref.2.2
def full := (reconstruct widths false ref.2.1 graphEdges (trace base)).get (by native_decide)
def reduced := (reconstruct widths true ref.2.1 graphEdges (trace online)).get (by native_decide)
def visits := (visitOrder full.1).get (by native_decide)
def x : Inputs ast base online :=
  ⟨ref.1,ref.2.1,ref.2.2,widths,full.1,reduced.1,visits,localEdges full.2,reduced.2⟩

set_option synthInstance.maxSize 4096 in
theorem run : LocalRun methods x := by
  have names : visitOrder full.1 = some visits := (Option.some_get _).symm
  obtain ⟨registered,grouped,rows,picks⟩ := stream_exact
    (states := ref.1) (ready := ref.2.1) (ref := ref.2.2) (es := full.2)
    built names (by native_decide) (by native_decide)
  constructor
  · native_decide
  · native_decide
  · exact scope_exact.mp (by native_decide)
  · exact scope_exact.mp (by native_decide)
  · exact built
  · change branchWidths ast budget = some widths
    exact (Option.some_get _).symm
  · change reconstruct widths false ref.2.1 graphEdges (trace base) =
      some (full.1,visits.flatMap (localEdges full.2))
    rw [← grouped]
    exact (Option.some_get _).symm
  · change reconstruct widths true ref.2.1 graphEdges (trace online) = some reduced
    exact (Option.some_get _).symm
  · exact registered
  · native_decide
  · exact names
  · exact rows
  · exact picks
  · exact AriaPublication.envelope_exact.mp (by native_decide)
  · exact AriaPublication.envelope_exact.mp (by native_decide)
  · native_decide
  · native_decide
  · native_decide
  · native_decide
  · exact AriaCommitRank.replay_scans (by native_decide)

theorem accepts : (AriaReport.audit methods ast base online).isSome = true :=
  (AriaQueueProducer.accepted run).1

theorem preserves (f : Failure) :
    Path (Erase (graph x.expansion)) (.live 0) (.observed f) ↔
    Path (Erase (step x.raw)) 0 (fault f) := (AriaQueueProducer.accepted run).2 f

#eval (x.ids.length,x.visits.length,full.2.length,x.raw.length,x.journal.rows.length)
end QueueTest
