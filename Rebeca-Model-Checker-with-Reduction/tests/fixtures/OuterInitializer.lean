import JournalReport
import JournalInitializer
import ScalarCppText

namespace OuterInitializer
open AriaInitializer AriaScalarCppText

def code := include_str "initializer.jvm"
theorem pin : code = listing method := by native_decide

theorem compiled (ty name rhs indent : String) :
    AriaInitializer.run code ty name rhs indent = some (emit ty name rhs indent) :=
  translation pin _ _ _ _

example : (AriaInitializer.run (code.replace "14 ifne 27" "14 ifne 17")
    "int" "x" "_ref_x" "").isNone = true := by native_decide

def snippet (ty name rhs : String) :=
  (AriaInitializer.run code ty name rhs "").getD "" ++ ";"
def block := snippet "int" "x" "ariaCheckedIntAdd({_ref_x, 1})" ++
  snippet "std::array<int, 2>" "values" "_ref_values" ++
  snippet "ProbeActor*" "target" "_ref_target"
def tokens := (lex block).get (by native_decide)
def fullCpp := include_str "full/ProbeActor.cpp"
def onlineCpp := include_str "online/ProbeActor.cpp"

theorem emitted : matchesTokens fullCpp tokens tokens = true ∧
    matchesTokens onlineCpp tokens tokens = true := by native_decide

theorem segments (src : String) (mode : src = fullCpp ∨ src = onlineCpp) :
    ∃ items before after, lex src = some items ∧ items = before ++ tokens ++ after := by
  apply checked_tokens_segment (sig := tokens)
  rcases mode with rfl | rfl
  · exact emitted.1
  · exact emitted.2

example : matchesTokens (fullCpp.replace "int ariaInit_x" "int _ref_x") tokens tokens = false :=
  by native_decide

open AriaProjection AriaReport
def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
theorem accepted : (audit methods ast full online).isSome = true := by native_decide
def witness := (audit methods ast full online).get accepted
open AriaCond AriaPorSafety AriaFinitePor AriaTimedJournalProof AriaFaultAuditCertificate
theorem preserves (render : AriaJournalJavaArraySend.Rendering) (reason : Failure) :
    Path (Erase (graph witness.capture.ref)) (.live 0) (.observed reason) ↔
    Path (Erase (step witness.capture.graphs.raw)) 0 (fault reason) := by
  obtain ⟨_,_,_,_,_,_,preserved⟩ := witness.staged pin render
  exact preserved reason
#print axioms compiled
#print axioms accepted
end OuterInitializer
