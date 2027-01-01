import JournalCommitRank
namespace ProjectionTest
open AriaAutomaticFrames AriaProjection
def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def parsed := readProjected methods ast full online
-- Establish the rank side of Local by replaying the incremental cycle
-- checks, without asking native_decide for certificate acceptance.
def capture := parsed.get (by native_decide)
theorem accepted :
    (AriaLocalEvidence.certify methods ast full online (fun _ => 0)).isSome = true := by
  have log : AriaCommitRank.replay [] capture.graphs.rows = true := by native_decide
  exact AriaCommitRank.scans_certify (c := capture) (Option.some_get _).symm
    (by native_decide) (AriaCommitRank.replay_scans log).choose_spec (by native_decide)
theorem evidence : ∃ c, parsed = some c ∧ Evidence c (fun _ => 0) := by
  obtain ⟨⟨c,h,_,ev⟩,_⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨c,h,ev⟩
noncomputable def certified := AriaLocalEvidence.certified_sound accepted
theorem decoded : AriaTypeVM.parse methods.types = some AriaTypeVM.code := by native_decide
theorem auditedTypes : (AriaSyntaxCodec.auditBodiesWith AriaTypeVM.inspect ast).toOption.isSome = true := by native_decide
example : AriaTypeVM.inspect 1 (AriaSyntaxCodec.encode (.literal (.arr #[.str "array", .str "int", .arr #[.str "2"]]) "0")) = false := by native_decide
example : AriaTypeVM.inspect 1 (AriaSyntaxCodec.encode (.literal (.arr #[.str "array", .str "int", .arr #[.num 2, .num 3]]) "0")) = true := by native_decide
noncomputable def order := AriaTypeVM.native_order evidence.choose_spec.1
noncomputable def typed := AriaTypeVM.typed_sound decoded evidence.choose_spec.1 _ evidence.choose_spec.2
noncomputable def guarantee := projected_sound evidence.choose_spec.1 _ evidence.choose_spec.2
#eval parsed.map (fun c => (c.states.length,c.emitted.length,c.graphs.raw.length,c.graphs.rows.length))
example : (readProjected methods ast (full.replace "FTTS_AUDIT COMPLETE" "") online).isNone = true :=
  by native_decide
example : matchesMethods { methods with projection := methods.projection.replace "BinaryExpression.getLeft" "BinaryExpression.getRight" } = false :=
  by native_decide
example : matchesMethods { methods with types := methods.types.replace "array" "type" } = false :=
  by native_decide
end ProjectionTest
