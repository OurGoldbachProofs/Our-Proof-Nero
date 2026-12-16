import Q484.FourierCut.GridPhysical

namespace Q484.FourierCut
open Q484.Readout Q484.Main Filter
noncomputable section

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))

private theorem affine_bound (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (c b u v : ℂ) :
    ∃ C : ℝ, ∀ (z : Fin n → ℂ) (r : ℝ), 1 ≤ r → ‖z‖ ≤ r →
      ‖(c * (L z - b) + u) / v‖ ≤ C * r := by
  let T := L.toContinuousLinearMap
  refine ⟨(‖c‖ * (‖T‖ + ‖b‖) + ‖u‖) / ‖v‖, ?_⟩
  intro z r hr hz
  have hl : ‖L z‖ ≤ ‖T‖ * r :=
    (T.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [norm_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, mul_assoc, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add hl (le_mul_of_one_le_right (norm_nonneg _) hr))) (norm_nonneg _))
    (le_mul_of_one_le_right (norm_nonneg _) hr)

set_option maxHeartbeats 1200000 in
theorem node_direction_bound (a : ℕ) :
    ∃ e₁ : ℕ, 0 < e₁ ∧ ∀ᶠ m : ℕ in atTop, ∀ z : Fin n → ℂ, ‖z‖ ≤ (m : ℝ)^a →
      ∀ i, (∑ j, ‖symbolDirections (shiftBasisMatrix (flattenShift n) period t (t.symm z)) i j‖) *
        (2 * Real.pi) ≤ (m : ℝ)^e₁ := by
  let h := flattenShift n
  have bound (i j : Fin (Fintype.card (Fin 1 × Letter (Fin n)))) :
      ∃ C : ℝ, ∀ (z : Fin n → ℂ) (r : ℝ), 1 ≤ r → ‖z‖ ≤ r →
        ‖symbolDirections (shiftBasisMatrix h period t (t.symm z)) i j‖ ≤ C * r := by
    simp only [symbolDirections, shiftBasisMatrix, shiftDirection, Matrix.of_apply,
      characterDirection, LinearMap.coe_mk, AddHom.coe_mk, shiftBasisDelta, periodDelta,
      LinearEquiv.apply_symm_apply]
    exact affine_bound _ _ _ _ _
  choose C hc using bound
  have hu : ∀ᶠ m : ℕ in atTop, ∀ i, (∑ j, C i j) * (2 * Real.pi) ≤ (m : ℝ) :=
    Filter.eventually_all.mpr fun i =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨a+1, Nat.succ_pos _, ?_⟩
  filter_upwards [hu, eventually_ge_atTop 1] with m hm hm1
  intro z hz i
  have hr : 1 ≤ (m : ℝ)^a := one_le_pow₀ (by exact_mod_cast hm1)
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => hc i j z _ hr hz)) (by positivity : 0 ≤ 2 * Real.pi)).trans ?_
  rw [← Finset.sum_mul, mul_right_comm, pow_succ, mul_comm ((m : ℝ)^a)]
  exact mul_le_mul_of_nonneg_right (hm i) (by positivity)

end
end Q484.FourierCut
