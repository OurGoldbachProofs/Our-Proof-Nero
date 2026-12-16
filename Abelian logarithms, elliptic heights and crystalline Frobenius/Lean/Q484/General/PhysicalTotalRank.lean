import Mathlib
namespace Q484.General

theorem physical_total_rank {n : ℕ} (hn : 0 < n) (r count unused rows dim : ℕ) :
    let loss := 2 * rows * dim / n
    let liftRank := unused + loss
    let total := r + count * liftRank + (loss + 1)
    (r + count * liftRank) * n + 2 * rows * dim ≤ total * n := by
  intro loss liftRank total
  unfold total
  rw [Nat.add_mul (r + count * liftRank) (loss + 1) n]
  have h : 2 * rows * dim < (loss + 1) * n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self loss)
  exact Nat.add_le_add_left h.le _
end Q484.General

