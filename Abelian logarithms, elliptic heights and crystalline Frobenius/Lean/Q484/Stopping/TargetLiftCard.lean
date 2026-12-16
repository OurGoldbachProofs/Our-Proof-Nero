import Mathlib

namespace Q484.Stopping

theorem target_lift_card (Λ A R G Y : Type) [Fintype Λ] [Fintype A] [Fintype R]
    [Fintype G] [Fintype Y] [DecidableEq R] {s bad t : ℕ}
    (hs : s ≤ bad * Fintype.card Y)
    (ht : t * (Fintype.card R * bad) ≤ Fintype.card G) :
    t * (Fintype.card Λ * (Fintype.card A * (Fintype.card R * s *
      Fintype.card (Y × G) ^ (Fintype.card R - 1)))) ≤
      Fintype.card (Λ × ((A × (R → G)) × (R → Y))) := by
  classical
  simp only [Fintype.card_prod, Fintype.card_fun]
  generalize Fintype.card R = n at *
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, mul_pow, pow_succ (Fintype.card G), pow_succ (Fintype.card Y)]
    calc
      _ ≤ t * (Fintype.card Λ * (Fintype.card A * (n.succ * (bad * Fintype.card Y) *
          (Fintype.card Y ^ n * Fintype.card G ^ n)))) := by gcongr
      _ = (t * (n.succ * bad)) * (Fintype.card Λ * Fintype.card A *
          Fintype.card G ^ n * Fintype.card Y ^ n * Fintype.card Y) := by ring
      _ ≤ Fintype.card G * (Fintype.card Λ * Fintype.card A *
          Fintype.card G ^ n * Fintype.card Y ^ n * Fintype.card Y) :=
        Nat.mul_le_mul_right _ ht
      _ = _ := by ring

end Q484.Stopping
