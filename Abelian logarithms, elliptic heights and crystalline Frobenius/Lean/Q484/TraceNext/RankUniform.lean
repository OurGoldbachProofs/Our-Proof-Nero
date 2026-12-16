import Q484.Scales.Paper

namespace Q484.TraceNext
open Q484.Scales Filter Asymptotics

noncomputable def stationWeight (R δ : ℝ) : ℝ := (max (12 / R) (2 * δ))⁻¹

theorem stationWeight_bounds {R δ : ℝ} (hR : 0 < R) :
    0 < stationWeight R δ ∧ 12 * stationWeight R δ ≤ R ∧
    ∀ dim corr : ℕ, (corr : ℝ) ≤ δ * dim →
      2 * (corr : ℝ) * stationWeight R δ ≤ dim := by
  have hp : 0 < max (12 / R) (2 * δ) :=
    (by positivity : 0 < 12 / R).trans_le (le_max_left _ _)
  unfold stationWeight
  refine ⟨inv_pos.mpr hp, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hp, mul_comm R]
    exact (div_le_iff₀ hR).mp (le_max_left _ _)
  · intro dim corr hc
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    exact le_trans (by linarith only [hc] : 2 * (corr : ℝ) ≤ dim * (2 * δ))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))

/-- A single width scale works simultaneously for all inverse powers of U. -/
theorem stationWeight_negligible {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    (δ : ℕ → ℝ)
    (hδ : ∀ c : ℝ, δ =o[atTop] (fun j => (auxU k (m j) : ℝ)^(-c))) (c : ℝ) :
    (fun j => (stationWeight (smoothR (m j)) (δ j))⁻¹) =o[atTop]
      (fun j => (auxU k (m j) : ℝ)^(-c)) := by
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [(h.U_R k c one_pos).bound (show 0 < ε / 12 by positivity),
    (hδ c).bound (show 0 < ε / 2 by positivity),
    h.m_top.eventually (U_pos k)] with j hs hd hu
  have hr := smoothR_pos (m j)
  have hu' : 0 < (auxU k (m j) : ℝ) := Nat.cast_pos.mpr hu
  have hp := Real.rpow_pos_of_pos hu' c
  simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_pos hr, abs_of_pos hp] at hs
  have hm : 0 < max (12 / smoothR (m j)) (2 * δ j) :=
    (by positivity : 0 < 12 / smoothR (m j)).trans_le (le_max_left _ _)
  rw [stationWeight, inv_inv, Real.norm_eq_abs, abs_of_pos hm]
  apply max_le
  · rw [Real.rpow_neg hu'.le, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      ← div_eq_mul_inv, div_le_div_iff₀ hr hp]
    linarith only [hs]
  · rw [Real.norm_eq_abs] at hd
    linarith only [hd, le_abs_self (δ j)]

end Q484.TraceNext
