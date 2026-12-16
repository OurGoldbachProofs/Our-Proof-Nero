import Mathlib

namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section
variable (K F : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Field F] [Algebra ℚ F] [IsAlgClosed F]

private def centerTensorEval : F ⊗[ℚ] K →ₐ[F] ((K →ₐ[ℚ] F) → F) :=
  AlgHom.pi fun i => Algebra.TensorProduct.lift (AlgHom.id F F)
    i (fun _ _ => Commute.all _ _)

private theorem centerTensorEval_tmul (a : F) (b : K) (i : (K →ₐ[ℚ] F)) :
    centerTensorEval K F (a ⊗ₜ[ℚ] b) i = a * i b := by
  exact Algebra.TensorProduct.lift_tmul (AlgHom.id F F) i (fun _ _ => Commute.all _ _) a b

private theorem centerTensorIndicator (i : (K →ₐ[ℚ] F)) :
    ∃ p : F ⊗[ℚ] K, ∀ j, centerTensorEval K F p j = if j = i then 1 else 0 := by
  have pair (j : (K →ₐ[ℚ] F)) : ∃ p : F ⊗[ℚ] K,
      centerTensorEval K F p i = 1 ∧ (j ≠ i → centerTensorEval K F p j = 0) := by
    by_cases h : j = i
    · exact ⟨1, by simp, fun hn => (hn h).elim⟩
    obtain ⟨b, hb⟩ : ∃ b, i b ≠ j b := by
      by_contra! he
      exact h (AlgHom.ext he).symm
    refine ⟨(i b - j b)⁻¹ •
      ((1 : F) ⊗ₜ[ℚ] b - j b ⊗ₜ[ℚ] (1 : K)), ?_, ?_⟩
    · simp [map_smul, centerTensorEval_tmul, inv_mul_cancel₀ (sub_ne_zero.mpr hb)]
    · intro _
      simp [map_smul, centerTensorEval_tmul]
  choose p hp using pair
  refine ⟨∏ j, p j, fun j => ?_⟩
  rw [map_prod, Finset.prod_apply]
  split
  · subst j
    exact Finset.prod_eq_one (fun k _ => (hp k).1)
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hp j).2 h)

private theorem centerTensorSurjective : Function.Surjective (centerTensorEval K F) := by
  choose p hp using centerTensorIndicator K F
  intro y
  refine ⟨∑ i, y i • p i, ?_⟩
  funext j
  simp [map_smul, Finset.sum_apply, hp]

def divisionCenterTensor : F ⊗[ℚ] K ≃ₐ[F] ((K →ₐ[ℚ] F) → F) := by
  have h : Module.finrank F (F ⊗[ℚ] K) = Module.finrank F ((K →ₐ[ℚ] F) → F) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, AlgHom.card]
  exact AlgEquiv.ofBijective (centerTensorEval K F)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (centerTensorEval K F).toLinearMap) h).mpr (centerTensorSurjective K F), centerTensorSurjective K F⟩

theorem divisionCenterTensor_tmul (a : F) (b : K) (i : (K →ₐ[ℚ] F)) :
    divisionCenterTensor K F (a ⊗ₜ[ℚ] b) i = a * i b :=
  centerTensorEval_tmul K F a b i

end
end Q484.Curve
