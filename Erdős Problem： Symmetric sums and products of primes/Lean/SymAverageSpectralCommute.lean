import Mathlib
open Filter Topology
open scoped InnerProductSpace
namespace Sym.Average
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem weak_commute (U : H ≃ₗᵢ[ℂ] H) (x : H) (A : H →L[ℂ] H)
    (f : Filter ℕ) [f.NeBot] (h : f ≤ atTop)
    (lim : ∀ z y : H, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      ⟪z,(U^j) x⟫_ℂ * ⟪(U^j) x,y⟫_ℂ) / n) f (𝓝 ⟪A z,y⟫_ℂ)) :
    ∀ z, A (U z) = U (A z) := by
  intro z
  apply ext_inner_right ℂ
  intro w
  obtain ⟨y,rfl⟩ := U.surjective w
  rw [U.inner_map_map]
  let a := fun j : ℕ => ⟪U z,(U^j) x⟫_ℂ * ⟪(U^j) x,U y⟫_ℂ
  have ha (j : ℕ) : ‖a j‖ ≤ ‖z‖ * ‖x‖ * (‖x‖ * ‖y‖) := by
    unfold a
    rw [norm_mul]
    simpa using (mul_le_mul (norm_inner_le_norm (𝕜 := ℂ) (U z) ((U^j) x))
      (norm_inner_le_norm (𝕜 := ℂ) ((U^j) x) (U y)) (norm_nonneg _) (by positivity))
  have hl : Tendsto (fun n : ℕ => (a 0 - a n) / (n : ℂ)) f (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (tendsto_const_nhds (x := 2 * (‖z‖ * ‖x‖ * (‖x‖ * ‖y‖)))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left h)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [ha 0,ha n])) (by positivity)
  have hd := (lim (U z) (U y)).sub (lim z y)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique hd
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  change _ = (∑ j ∈ Finset.range n, a j) / (n : ℂ) - _
  rw [← sub_div]
  congr 1
  have hs (j : ℕ) : a (j+1) = ⟪z,(U^j) x⟫_ℂ * ⟪(U^j) x,y⟫_ℂ := by
    simp [a,pow_succ']
  simp_rw [← hs]
  have e := (Finset.sum_range_succ a n).symm.trans (Finset.sum_range_succ' a n)
  linear_combination -e
#print axioms weak_commute
end Sym.Average
