import Mathlib

namespace Q484.Smooth

theorem globalShift_register_budget {n r : ℕ} (hr : 2 ≤ r) (hn : n ≤ r^2) :
    4 * r^3 * n ≤ r^8 := by
  have h : 4 ≤ r^3 := by
    exact le_trans (by decide : 4 ≤ (2 : ℕ)^3) (Nat.pow_le_pow_left hr _)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ h) hn).trans (le_of_eq (by ring))

theorem globalShift_precision {n J : ℕ} {ε δ B ρ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hε : 0 ≤ ε) (_hδ : 0 ≤ δ)
    (h : ε ≤ ρ^J * min 1 (δ / (((n : ℝ) + 1) * (B + 1)^n))) :
    (n : ℝ) * (ε / ρ^J) * (B + ε / ρ^J)^(n-1) ≤ δ := by
  have ht := (div_le_iff₀' (pow_pos hρ J)).mpr h
  have he := ht.trans (min_le_left _ _)
  have hp := (le_div_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * (B + 1)^n)).mp
    (ht.trans (min_le_right _ _))
  apply le_trans _ hp
  rw [show ε / ρ^J * (((n : ℝ) + 1) * (B + 1)^n) =
    ((n : ℝ) + 1) * (ε / ρ^J) * (B + 1)^n by ring]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ?_
    (by positivity) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl B) he) _).trans ?_
  exact pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)

end Q484.Smooth


