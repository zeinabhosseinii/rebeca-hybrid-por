import JournalCycleProducer
open AriaCycleProducer AriaOnlineCommitCertificate

-- ReplayQueueMemory's three POR_COMMIT rows, with native IDs and slots.
def commits : List Row := [⟨2,[0,1],[5,6]⟩,⟨6,[0],[8]⟩,⟨5,[0],[8]⟩]
theorem run : Commits [] commits [[5,6],[8],[8]] := by
  unfold commits
  refine Commits.add (fun t => [t]) ?_ (Commits.add (fun t => [t]) ?_
    (Commits.add (fun t => [t]) ?_ .stop))
  · intro t ht
    simp at ht
    rcases ht with rfl | rfl <;> exact .fresh (by decide) (by simp)
  · intro t ht
    simp at ht
    subst t
    exact .fresh (by decide) (by decide)
  · intro t ht
    simp at ht
    subst t
    exact .existing (.push (by decide) (by decide) .stop)
def acyclic := all_commits run

example : Scan [(3,4),(3,4)] 2 [3] [] [4,3] := by
  exact .push (by decide) (by decide) (.push (by decide) (by decide)
    (.skip (by decide) (by decide) .stop))

example : ¬ Scan [(3,2)] 2 [3] [] final := by
  intro h
  have p := scan_sound h (by simp) (by simp)
  exact p.1 (p.2.2 (3,2) (by simp) (p.2.1 3 (by simp)))
