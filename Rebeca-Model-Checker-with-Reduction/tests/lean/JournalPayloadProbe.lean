import JournalAllocation

namespace AriaPayloadProbe

def parse (line : String) : Option (Nat × List Nat) := do
  let "PAYLOAD" :: fields := line.splitOn " " | none
  let first :: n :: width :: ids ← fields.mapM String.toNat? | none
  guard (first ≤ 1)
  let count := if width = 0 then 0 else n
  guard (count = ids.length)
  guard (first = 0 ∨ ids = List.range count)
  return (count, ids)

def rows (log : String) := log.trim.splitOn "\n"

def check (log : String) : Bool :=
  (rows log).all fun line =>
    match parse line with
    | none => false
    | some (n, ids) => decide (ids.Perm (List.range n))

theorem exact_snapshot (ok : check log = true) (mem : line ∈ rows log) :
    ∃ n ids, parse line = some (n,ids) ∧ ids.Nodup ∧
      ∀ k, k ∈ ids ↔ k < n := by
  have h := List.all_eq_true.mp ok line mem
  cases e : parse line with
  | none => simp [e] at h
  | some p =>
    obtain ⟨n,ids⟩ := p
    have perm : ids.Perm (List.range n) := by simpa [e] using h
    exact ⟨n,ids,rfl,perm.nodup_iff.mpr List.nodup_range,
      fun k => perm.mem_iff.trans List.mem_range⟩

#print axioms exact_snapshot
end AriaPayloadProbe
