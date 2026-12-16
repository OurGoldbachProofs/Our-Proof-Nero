import Mathlib

namespace Q484.Stopping

theorem target_edge_card (a b c k N h t : ℕ) (ht : t * h ≤ N) (hk : 0 < k) :
    t * (a * (b * (c * (N ^ (k - 1) * h)))) ≤ a * ((b * N ^ k) * c) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    calc
      _ = (t * h) * (a * b * c * N ^ k) := by ring
      _ ≤ N * (a * b * c * N ^ k) := Nat.mul_le_mul_right _ ht
      _ = _ := by ring

end Q484.Stopping
