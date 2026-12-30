import JournalWorklistReplay

namespace AriaTotalSearch
open AriaWorklist AriaPathCoverage AriaTimedJournalProof AriaFinitePor
open AriaFaultAuditCertificate

-- A preference may promote a pending state but cannot invent a new one.
abbrev Preference := List Nat → Nat → List Nat

def explore (next : Expansion Nat) (prefer : Preference) :
    Nat → List Nat → List Nat → Option (List Nat)
  | _, done, [] => some done
  | 0, _, _::_ => none
  | fuel+1, done, s::pending =>
    explore next prefer fuel (s::done) (enqueue next s done pending (prefer done s))

theorem total {next : Expansion Nat} {domain : List Nat}
    (closed : ∀ s ∈ domain, ∀ a t, (a,.advance t) ∈ next s → t ∈ domain)
    (prefer : Preference) (fuel : Nat) (remaining done todo : List Nat)
    (budget : remaining.length ≤ fuel)
    (pending : ∀ s ∈ todo, s ∈ domain ∧ s ∉ done)
    (available : ∀ s ∈ domain, s ∉ done → s ∈ remaining) :
    ∃ final, explore next prefer fuel done todo = some final ∧ Drain next done todo final := by
  induction fuel generalizing remaining done todo with
  | zero =>
    cases todo with
    | nil => exact ⟨_, rfl, .stop⟩
    | cons s rest =>
      obtain ⟨mem, fresh⟩ := pending s (by simp)
      have := List.length_pos_of_mem (available s mem fresh)
      omega
  | succ n ih =>
    cases todo with
    | nil => exact ⟨_, rfl, .stop⟩
    | cons s rest =>
      obtain ⟨mem, fresh⟩ := pending s (by simp)
      let later := enqueue next s done rest (prefer done s)
      have smaller : (remaining.erase s).length ≤ n := by
        rw [List.length_erase_of_mem (available s mem fresh)]
        omega
      have inv : ∀ t ∈ later, t ∈ domain ∧ t ∉ s::done := by
        intro t ht
        obtain ⟨why,new⟩ := queued.mp ht
        refine ⟨?_,new⟩
        rcases why with old | ⟨a,h⟩
        · exact (pending t (List.mem_cons_of_mem _ old)).1
        · exact closed s mem a t h
      have avail : ∀ t ∈ domain, t ∉ s::done → t ∈ remaining.erase s := by
        intro t ht untaken
        simp only [List.mem_cons, not_or] at untaken
        exact (List.mem_erase_of_ne untaken.1).mpr (available t ht untaken.2)
      obtain ⟨final,run,drain⟩ := ih _ _ _ smaller inv avail
      refine ⟨final,run,.pop ?_ ?_ drain⟩
      · intro t h
        by_cases seen : t ∈ s::done
        · exact .inl seen
        · exact .inr (queued.mpr ⟨.inl h,seen⟩)
      · intro a t h
        by_cases seen : t ∈ s::done
        · exact .inl seen
        · exact .inr (queued.mpr ⟨.inr ⟨a,h⟩,seen⟩)

theorem all_paths {next : Expansion Nat} {domain : List Nat}
    (initial : 0 ∈ domain)
    (closed : ∀ s ∈ domain, ∀ a t, (a,.advance t) ∈ next s → t ∈ domain)
    (prefer : Preference) (fuel : Nat) (budget : domain.length ≤ fuel) :
    ∃ final, explore next prefer fuel [] [0] = some final ∧
      ∀ events, Run id (step (final.flatMap (row next))) (live 0) events ↔
        Run encode (graph next) (.live 0) events := by
  obtain ⟨final,run,drain⟩ := total closed prefer fuel domain [] [0] budget
    (by simpa using initial) (fun _ h _ => h)
  exact ⟨final,run,drained_paths drain (fun _ _ => List.Perm.refl _)⟩

#print axioms all_paths

open AriaScopes AriaJournalJavaArraySend AriaNativeReplay AriaCond AriaPorSafety
open AriaNativeAttempts AriaOnlineCommitCertificate AriaJournalReadyFrames

-- Re-explore with arbitrary preferences, including orders different from
-- the one witnessed by the native trace. Only the original trace is audited.
theorem audited_orders (ok : verifyScoped ast exhaustive online observe = some (raw,rows))
    (visited : checkOrder ast exhaustive = some order) :
    ∃ states ready ref,
      model ast (rowBudget (trace exhaustive)) = some (states,ready,ref) ∧
      (∀ prefer fuel, order.length ≤ fuel → ∃ final,
        explore ref prefer fuel [] [0] = some final ∧
        ∀ events, Run id (step (final.flatMap (row ref))) (live 0) events ↔
          Run encode (graph ref) (.live 0) events) ∧
      (∀ reason : Failure, Path (Erase (graph ref)) (.live 0) (.observed reason) ↔
        Path (Erase (step raw)) (live 0) (fault reason)) ∧
      (∀ decision ∈ rows, AriaJournalFaultAwareAudit.CommitValid (edgesOf states ref)
        raw observe (AriaJournalTranscriptProducer.proposal states (edgesOf states ref)
          raw (seenOf raw) rows).rank decision) := by
  obtain ⟨states,ready,ref,_,_,_,m,_,_,_,drain,reach,_,errors,valid⟩ := checked_run ok visited
  refine ⟨states,ready,ref,m,?_,errors,valid⟩
  intro prefer fuel bound
  apply all_paths ((reach 0).mpr (.refl _)) _ prefer fuel bound
  intro s hs a t edge
  exact List.mem_reverse.mp ((drained drain).2 s (List.mem_reverse.mpr hs) (by simp) a t edge)

#print axioms audited_orders
end AriaTotalSearch
