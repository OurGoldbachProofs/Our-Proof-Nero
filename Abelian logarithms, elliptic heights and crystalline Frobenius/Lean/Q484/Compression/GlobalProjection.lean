import Q484.Compression.GlobalTangent

namespace Q484.Compression
open Q484.Readout

theorem grid_projection_error {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (full : Finset σ) (H H' : ↥full → Fin n → ℂ)
    (E B : ℝ) (he : 0 ≤ E) (hb : 0 ≤ B)
    (ht : ∀ j x, ‖gridLabelB full H' j x - gridLabelB full H j x‖ ≤
      E * ∑ i, ‖(x i : ℂ)‖)
    (hH : ∀ j i, ‖H j i‖ ≤ B)
    (j : ↥full) (δ : Fin n → ℤ) (V : Fin n → ℕ)
    (hv : ∀ i, (δ i).natAbs ≤ V i) :
    ‖gridLabelB full H' j δ - gridLabelB full H j δ‖ ≤ E * ∑ i, (V i : ℝ) ∧
    ‖gridLabelB full H j δ‖ ≤ B * ∑ i, (V i : ℝ) := by
  have hh (i : Fin n) : ‖(δ i : ℂ)‖ ≤ (V i : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hv i
  refine ⟨(ht j δ).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hh i) he), ?_⟩
  change ‖∑ i, (δ i : ℂ) * H j i‖ ≤ _
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul (hH j i) (hh i) (norm_nonneg _) hb

end Q484.Compression
