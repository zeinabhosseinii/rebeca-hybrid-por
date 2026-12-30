import JournalPayloadProbe
import JournalSyntaxCodec

namespace AriaScopes

inductive Event where
  | promoted (key : String × String × String × String)
  | attempt (key : String × String × String × String)
  | enter (actor : String)
  | leave (actor : String)
  | snap (capacity width : String)
  | invalid

open Event

def event (line : String) : Option Event :=
  match line.splitOn " " with
  | "FTTS_AUDIT" :: "PROMOTED" :: s :: a :: i :: k :: _ => some (.promoted (s,a,i,k))
  | "FTTS_AUDIT" :: "ATTEMPT" :: s :: a :: i :: k :: _ => some (.attempt (s,a,i,k))
  | ["SCOPE","enter",a] => some (.enter a)
  | ["SCOPE","exit",a] => some (.leave a)
  | "PAYLOAD" :: "0" :: n :: w :: _ => some (.snap n w)
  | "PAYLOAD" :: "1" :: _ => none
  | "SCOPE" :: _ | "PAYLOAD" :: _ | "FTTS_AUDIT" :: "PROMOTED" :: _
  | "FTTS_AUDIT" :: "ATTEMPT" :: _ => some .invalid
  | _ => none

-- Trial executions can be uncommitted. Every committed attempt must have
-- its own dispatch, and no uncommitted execution is allowed in the full run.
inductive Aligned (online : Bool) : List Event → Prop where
  | done : Aligned online []
  | dispatch : Aligned online rest → Aligned online
      (promoted (s,a,i,k) :: enter a :: snap n w :: snap n w :: leave a ::
        attempt (s,a,i,k) :: rest)
  | trial : online = true → Aligned online rest → Aligned online
      (enter a :: snap n w :: snap n w :: leave a :: rest)

def scan (online : Bool) : List Event → Bool
  | [] => true
  | promoted p :: enter a :: snap n w :: snap m v :: leave b :: attempt q :: rest =>
    decide (p = q ∧ p.2.1 = a ∧ a = b ∧ n = m ∧ w = v) && scan online rest
  | enter a :: snap n w :: snap m v :: leave b :: rest =>
    decide (online = true ∧ a = b ∧ n = m ∧ w = v) && scan online rest
  | _ => false

theorem scan_sound (ok : scan online es = true) : Aligned online es := by
  induction es using scan.induct with
  | case1 => exact .done
  | case2 p a n w m v b q rest ih =>
    obtain ⟨s,c,i,k⟩ := p
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,h⟩ := ok
    exact .dispatch (ih h)
  | case3 a n w m v b rest ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨h,rfl,rfl,rfl⟩,r⟩ := ok
    exact .trial h (ih r)
  | case4 => simp_all [scan]

def lines (text : String) := text.splitOn "\n"
def events (text : String) := (lines text).filterMap event
def snapshots (text : String) := String.intercalate "\n" ((lines text).filter (·.startsWith "PAYLOAD "))
def trace (text : String) := String.intercalate "\n" ((lines text).filter fun l =>
  !(l.startsWith "PAYLOAD " || l.startsWith "SCOPE "))

def check (online : Bool) (text : String) :=
  scan online (events text) && AriaPayloadProbe.check (snapshots text)

theorem scan_complete (h : Aligned online es) : scan online es = true := by
  induction h with
  | done => rfl
  | dispatch _ ih => simp [scan,ih]
  | trial enabled _ ih => subst online; simp [scan,ih]

def ScopeEvidence (online : Bool) (text : String) : Prop :=
  Aligned online (events text) ∧
    ∀ line ∈ AriaPayloadProbe.rows (snapshots text), ∃ n ids,
      AriaPayloadProbe.parse line = some (n,ids) ∧ ids.Perm (List.range n)

theorem scope_exact : check online text = true ↔ ScopeEvidence online text := by
  rw [check, Bool.and_eq_true, AriaPayloadProbe.check, List.all_eq_true]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨scan_sound s,fun line mem => ?_⟩
    specialize h line mem
    cases e : AriaPayloadProbe.parse line with
    | none => simp [e] at h
    | some p =>
      obtain ⟨n,ids⟩ := p
      exact ⟨n,ids,rfl,by simpa [e] using h⟩
  · rintro ⟨s,h⟩
    refine ⟨scan_complete s,fun line mem => ?_⟩
    obtain ⟨n,ids,e,perm⟩ := h line mem
    simp [e,perm]

#print axioms scope_exact
#print axioms scan_sound
end AriaScopes

namespace AriaScopes
open AriaNativeReplay AriaTimedJournalProof AriaJournalJavaArraySend AriaFinitePor AriaFaultAuditCertificate
open AriaOnlineCommitCertificate AriaJournalReadyFrames AriaNativeAttempts

def verifyScoped (ast exhaustive online : String) (observe : Nat → Nat) :=
  if (AriaSyntaxCodec.auditBodies ast).toOption.isSome && check false exhaustive && check true online
  then replay ast (trace exhaustive) (trace online) observe
  else none

theorem scoped_sound (ok : verifyScoped ast exhaustive online observe = some (raw,rows)) :
    Aligned false (events exhaustive) ∧ Aligned true (events online) ∧
    AriaPayloadProbe.check (snapshots exhaustive) = true ∧
    AriaPayloadProbe.check (snapshots online) = true ∧
    ∃ states ready reference,
      @modelWith AriaJournalPrimitives.cpp ast (rowBudget (trace exhaustive)) = some (states,ready,reference) ∧
      (∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔
        AriaCond.Path (AriaPorSafety.Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ row ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states reference)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states reference)
          raw (seenOf raw) rows).rank row) := by
  unfold verifyScoped at ok
  split at ok
  · rename_i h
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨_,full,fs⟩,reduced,rs⟩ := h
    exact ⟨scan_sound full, scan_sound reduced, fs, rs, cpp_replay_sound ok⟩
  · contradiction

#print axioms scoped_sound
end AriaScopes

namespace AriaScopes
open AriaNativeReplay AriaTimedJournalProof AriaJournalJavaArraySend AriaFinitePor
open AriaFaultAuditCertificate AriaOnlineCommitCertificate AriaJournalReadyFrames AriaNativeAttempts

theorem singleton_failure (f reason : Failure) :
    AriaCond.Path (AriaPorSafety.Erase (step [(live 0,0,fault f)])) (live 0) (fault reason)
      ↔ reason = f := by
  constructor
  · intro path
    have ne : live 0 ≠ fault reason := by simp [live,fault]
    generalize h : fault reason = dst at path
    cases path with
    | refl => exact False.elim (ne h.symm)
    | cons edge tail =>
      obtain ⟨a, edge⟩ := edge
      simp [step] at edge
      obtain ⟨_,rfl⟩ := edge
      cases tail with
      | refl => exact fault_injective.mp h
      | cons e _ =>
        obtain ⟨b,e⟩ := e
        simp [step,live,fault] at e
  · rintro rfl
    exact .cons ⟨0,List.mem_singleton_self _⟩ (.refl _)

theorem initial_deadlock_exact
    (ok : verifyScoped ast exhaustive online observe = some ([(live 0,0,fault .deadlock)],rows)) :
    ∃ states ready reference,
      @modelWith AriaJournalPrimitives.cpp ast (rowBudget (trace exhaustive)) = some (states,ready,reference) ∧
      ∀ reason : Failure, AriaCond.Path (AriaPorSafety.Erase (graph reference))
        (.live 0) (.observed reason) ↔ reason = .deadlock := by
  obtain ⟨_,_,_,_,states,ready,reference,built,errors,_⟩ := scoped_sound ok
  exact ⟨states,ready,reference,built,fun reason => (errors reason).trans (singleton_failure _ _)⟩

#print axioms initial_deadlock_exact
end AriaScopes

namespace AriaScopes
/-- Admission to the language fragment alone cannot replace audit emission.
    In particular a normal run with no payload records cannot be certified. -/
theorem missing_payload_rejected (ast full online : String) (observe : Nat → Nat)
    (missing : snapshots full = "") : verifyScoped ast full online observe = none := by
  have empty : AriaPayloadProbe.check "" = false := by native_decide
  simp [verifyScoped,check,missing,empty]

#print axioms missing_payload_rejected
end AriaScopes
