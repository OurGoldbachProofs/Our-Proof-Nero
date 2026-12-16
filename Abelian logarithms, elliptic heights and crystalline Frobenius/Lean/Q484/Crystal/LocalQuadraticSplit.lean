import Mathlib

namespace Q484.Crystal
open scoped TensorProduct

variable {K F : Type*} [Field K] [Field F] [Algebra ℚ K] [Algebra ℚ F]

noncomputable def local_quadratic_eval (σ : K →ₐ[ℚ] F) : (F ⊗[ℚ] K) →ₐ[F] F :=
  Algebra.TensorProduct.lift (AlgHom.id F F) σ (fun _ _ => Commute.all _ _)

theorem local_quadratic_eval_tmul (σ : K →ₐ[ℚ] F) (a : F) (x : K) :
    local_quadratic_eval σ (a ⊗ₜ[ℚ] x) = a * σ x := by
  exact Algebra.TensorProduct.lift_tmul (AlgHom.id F F) σ
    (fun _ _ => Commute.all _ _) a x

theorem local_quadratic_surjective (σ τ : K →ₐ[ℚ] F) (hne : σ ≠ τ) :
    Function.Surjective ((local_quadratic_eval σ).prod (local_quadratic_eval τ)) := by
  have hex : ∃ x, σ x ≠ τ x := by
    by_contra! h
    exact hne (AlgHom.ext h)
  obtain ⟨x, hx⟩ := hex
  rintro ⟨a,b⟩
  let c := (a-b) / (σ x - τ x)
  have hc : c * (σ x - τ x) = a-b := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  refine ⟨(c ⊗ₜ[ℚ] x) + ((b - c * τ x) ⊗ₜ[ℚ] (1 : K)), ?_⟩
  apply Prod.ext
  · change local_quadratic_eval σ _ = a
    rw [map_add, local_quadratic_eval_tmul, local_quadratic_eval_tmul, map_one]
    linear_combination hc
  · change local_quadratic_eval τ _ = b
    rw [map_add, local_quadratic_eval_tmul, local_quadratic_eval_tmul, map_one]
    ring

noncomputable def local_quadratic_split [FiniteDimensional ℚ K]
    (hd : Module.finrank ℚ K = 2) (σ τ : K →ₐ[ℚ] F) (hne : σ ≠ τ) :
    (F ⊗[ℚ] K) ≃ₐ[F] F × F := by
  let f := (local_quadratic_eval σ).prod (local_quadratic_eval τ)
  have hdim : Module.finrank F (F ⊗[ℚ] K) = Module.finrank F (F × F) := by
    rw [Module.finrank_baseChange, hd, Module.finrank_prod, Module.finrank_self]
  have hs : Function.Surjective f.toLinearMap := local_quadratic_surjective σ τ hne
  exact AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hdim).mpr hs, hs⟩

end Q484.Crystal
