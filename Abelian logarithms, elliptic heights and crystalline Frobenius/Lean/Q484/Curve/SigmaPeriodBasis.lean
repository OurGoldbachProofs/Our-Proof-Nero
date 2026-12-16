import Mathlib

namespace Q484.Curve
open Module
open scoped TensorProduct ComplexConjugate
set_option maxHeartbeats 1400000

theorem sigmaPeriodBasis {d : ℕ} (b : Fin (2*d) → Fin d → ℂ)
    (h : Basis (Fin (2*d)) ℂ ((Fin d → ℂ) × (Fin d → ℂ)))
    (hh : ∀ i, h i = (b i, fun j => conj (b i j))) :
    let M := Submodule.span ℚ (Set.range b)
    ∃ e : (ℂ ⊗[ℚ] ↥M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)),
      ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (M.subtype x, fun i => conj (M.subtype x i)) := by
  classical
  intro M
  let c : (Fin d → ℂ) →+ (Fin d → ℂ) := {
    toFun := fun x j => conj (x j)
    map_zero' := by funext j; simp
    map_add' := by intros; funext j; simp }
  let p := M.subtype.prod (c.toRatLinearMap.comp M.subtype)
  let f : ℂ →ₗ[ℚ] ↥M →ₗ[ℚ] ((Fin d → ℂ) × (Fin d → ℂ)) :=
    (LinearMap.toSpanSingleton ℂ _ p).restrictScalars ℚ
  let q := TensorProduct.lift f
  have hq (z : ℂ) (x : M) : q (z ⊗ₜ[ℚ] x) = z • p x := rfl
  let t : (ℂ ⊗[ℚ] ↥M) →ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)) := {
    toFun := q
    map_add' := map_add q
    map_smul' := by
      intro z y
      change q (z • y) = z • q y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [smul_add,map_add,hu,hv,map_add,smul_add]
      | tmul w x => rw [TensorProduct.smul_tmul',smul_eq_mul,hq,hq,mul_smul] }
  have ht (x : M) : t ((1 : ℂ) ⊗ₜ[ℚ] x) = (M.subtype x,fun i => conj (M.subtype x i)) :=
    (hq 1 x).trans (one_smul ℂ (p x))
  have surj : Function.Surjective t := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← h.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [hh]
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] (⟨b i,Submodule.subset_span ⟨i,rfl⟩⟩ : M), ht _⟩
  letI : FiniteDimensional ℚ ↥M := FiniteDimensional.span_of_finite ℚ (Set.finite_range b)
  have dim : finrank ℂ (ℂ ⊗[ℚ] ↥M) = finrank ℂ ((Fin d → ℂ) × (Fin d → ℂ)) := by
    refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective surj)
    rw [Module.finrank_baseChange,Module.finrank_eq_card_basis h]
    exact finrank_range_le_card b
  exact ⟨LinearEquiv.ofBijective t
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := t) dim).mpr surj,surj⟩,ht⟩

end Q484.Curve
