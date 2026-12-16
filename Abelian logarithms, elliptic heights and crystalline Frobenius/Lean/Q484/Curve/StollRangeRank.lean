import Q484.Rank.TensorLog
namespace Q484.Curve
open Q484.Rank Module

theorem stoll_range_rank {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ A)] :
    FiniteDimensional ℚ (TensorProduct ℤ ℚ f.range) ∧
    finrank ℚ (TensorProduct ℤ ℚ f.range) ≤ finrank ℚ (TensorProduct ℤ ℚ A) := by
  let g := rationalLift ((rationalTensor f.range).comp f.rangeRestrict)
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
    obtain ⟨z,hz⟩ := y.property
    have e : f.rangeRestrict z = y := Subtype.ext hz
    have h : g (rationalTensor A z) = (a : ℚ) • x := by
      unfold g
      rw [rationalLift_apply,AddMonoidHom.comp_apply,e,Int.cast_smul_eq_zsmul,hy]
    refine ⟨(a : ℚ)⁻¹ • rationalTensor A z,?_⟩
    rw [map_smul,h,inv_smul_smul₀ (by exact_mod_cast ha : (a : ℚ) ≠ 0)]
  exact ⟨FiniteDimensional.of_surjective g sur,LinearMap.finrank_le_finrank_of_surjective sur⟩

end Q484.Curve
