import Mathlib

namespace Q484.Tubes

theorem padRootsExact {n u : ℕ} (h : n ≤ u) (roots : Fin n → ℂ) (a : ℂ) :
    ∃ p : Fin u → ℂ, ∀ z : ℂ,
      (∏ i, ‖z - p i‖) = ‖z - a‖ ^ (u - n) * (∏ i, ‖z - roots i‖) := by
  induction u, h using Nat.le_induction with
  | base => exact ⟨roots, fun z => by simp⟩
  | succ u hu ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Fin.cons a p, fun z => ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hp z, show u + 1 - n = u - n + 1 by omega, pow_succ]
    ring

theorem padRoots {n u : ℕ} (h : n ≤ u) (roots : Fin n → ℂ) (a : ℂ)
    (r c : ℝ) (hc : 0 ≤ c) :
    ∃ p : Fin u → ℂ, ∀ z : ℂ, ‖z - a‖ ≤ r →
      c / (max 1 r)^u * (∏ i, ‖z - p i‖) ≤ c * (∏ i, ‖z - roots i‖) := by
  obtain ⟨p, hp⟩ := padRootsExact h roots a
  refine ⟨p, fun z hz => ?_⟩
  have hmax : 1 ≤ max (1 : ℝ) r := le_max_left _ _
  have hpos : 0 < (max (1 : ℝ) r)^u := pow_pos (zero_lt_one.trans_le hmax) _
  have hb : ‖z - a‖ ^ (u - n) ≤ (max 1 r)^u :=
    (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_max_right _ _)) _).trans
      (pow_le_pow_right₀ hmax (Nat.sub_le _ _))
  rw [hp z, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hb (div_nonneg hc hpos.le)).trans_eq
    (div_mul_cancel₀ c hpos.ne')

end Q484.Tubes
