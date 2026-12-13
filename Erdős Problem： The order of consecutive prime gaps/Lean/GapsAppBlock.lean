import Mathlib
open Filter Topology
namespace GapsApp.Blocks
noncomputable section

def start : ℕ → ℕ
  | 0 => 0
  | j+1 => start j + ⌊Real.sqrt (Real.log (start j))⌋₊ + 4

theorem next (j : ℕ) : start (j+1) = start j + ⌊Real.sqrt (Real.log (start j))⌋₊ + 4 := rfl

theorem inc : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [next]
  omega

theorem exists_block (n : ℕ) : ∃ j, start j ≤ n ∧ n < start (j+1) := by
  have h : ∃ j, n < start (j+1) := ⟨n,lt_of_lt_of_le (Nat.lt_succ_self n) (inc.id_le _)⟩
  refine ⟨Nat.find h,?_, Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => exact Nat.zero_le _
  | succ j => exact le_of_not_gt (Nat.find_min h (show j < Nat.find h by omega))

def index (n : ℕ) := Classical.choose (exists_block n)
theorem spec (n : ℕ) : start (index n) ≤ n ∧ n < start (index n + 1) :=
  Classical.choose_spec (exists_block n)

def gap (n : ℕ) := ⌊Real.log (start (index n))⌋₊ + 1 +
  min (n - start (index n) - 1) (start (index n + 1) - start (index n) - 3)

theorem at_block {n j : ℕ} (lo : start j ≤ n) (hi : n < start (j+1)) :
    gap n = ⌊Real.log (start j)⌋₊ + 1 + min (n - start j - 1) (start (j+1) - start j - 3) := by
  have a := inc.lt_iff_lt.mp (lt_of_le_of_lt lo (spec n).2)
  have b := inc.lt_iff_lt.mp (lt_of_le_of_lt (spec n).1 hi)
  unfold gap
  rw [show index n = j by omega]

theorem descent (n : ℕ) (h : gap n > gap (n+1)) :
    gap (n+1) = gap (n+2) ∧ (0<n → gap (n-1)=gap n) := by
  obtain ⟨j,lo,hi⟩ := exists_block n
  have length := next j
  have length' := next (j+1)
  by_cases s : n+1 < start (j+1)
  · rw [at_block lo hi,at_block (by omega : start j ≤ n+1) s] at h
    omega
  constructor
  · rw [at_block (by omega : start (j+1) ≤ n+1) (by omega),
        at_block (by omega : start (j+1) ≤ n+2) (by omega)]
    omega
  · intro _
    rw [at_block (by omega : start j ≤ n-1) (by omega),at_block lo hi]
    omega

theorem increasing {n j k : ℕ} (lo : start j + 1 ≤ n) (hi : n+k+2 ≤ start (j+1)) :
    StrictMono (fun i : Fin k => gap (n+i.val)) := by
  intro a b h
  change gap (n+a.val) < gap (n+b.val)
  rw [at_block (by omega : start j ≤ n+a.val) (by omega),
      at_block (by omega : start j ≤ n+b.val) (by omega)]
  omega

theorem bounds (n : ℕ) :
    start (index n) ≤ n ∧ n < start (index n) + ⌊Real.sqrt (Real.log (start (index n)))⌋₊ + 4 ∧
    ⌊Real.log (start (index n))⌋₊ + 1 ≤ gap n ∧
    gap n ≤ ⌊Real.log (start (index n))⌋₊ + ⌊Real.sqrt (Real.log (start (index n)))⌋₊ + 4 := by
  have h := spec n
  unfold gap
  rw [next] at h ⊢
  omega
end
end GapsApp.Blocks
