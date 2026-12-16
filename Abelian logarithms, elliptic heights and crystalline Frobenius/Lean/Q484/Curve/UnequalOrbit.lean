import Q484.Rank.Tensor

namespace Q484.Curve
open Module Q484.Rank

theorem finite_block_action {B : Type*} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    (G : Subgroup (B ≃ₐ[ℚ] B))
    (orbit : ∀ x : B, (Set.range fun σ : G => σ.val x).Finite) : Finite G := by
  let b := Module.finBasis ℚ B
  let S := fun i => Set.range fun σ : G => σ.val (b i)
  letI : ∀ i, Fintype ↥(S i) := fun i => (orbit (b i)).fintype
  let f : G → ∀ i, ↥(S i) := fun σ i => ⟨σ.val (b i),σ,rfl⟩
  apply Finite.of_injective f
  intro σ τ h
  have he : σ.val.toLinearEquiv.toLinearMap = τ.val.toLinearEquiv.toLinearMap := by
    apply b.ext
    intro i
    exact congrArg Subtype.val (congrFun h i)
  apply Subtype.ext
  exact DFunLike.ext _ _ (fun x => LinearMap.congr_fun he x)

theorem finite_integral_block_action {B L : Type*} [Ring B] [Algebra ℚ B]
    [FiniteDimensional ℚ B] [AddCommGroup L] (G : Subgroup (B ≃ₐ[ℚ] B))
    (e : TensorProduct ℤ ℚ L ≃ₗ[ℚ] B)
    (orbit : ∀ x : L, (Set.range fun σ : G => σ.val (e (rationalTensor L x))).Finite) :
    Finite G := by
  apply finite_block_action G
  intro x
  obtain ⟨n,hn,y,hy⟩ := rationalTensor_denominator (e.symm x)
  apply ((orbit y).image (fun z => (n : ℚ)⁻¹ • z)).subset
  rintro _ ⟨σ,rfl⟩
  refine ⟨_,⟨σ,rfl⟩,?_⟩
  change (n : ℚ)⁻¹ • σ.val (e (rationalTensor L y)) = σ.val x
  rw [← hy,map_zsmul,e.apply_symm_apply,map_zsmul,← Int.cast_smul_eq_zsmul ℚ,
    inv_smul_smul₀ (Int.cast_ne_zero.mpr hn)]

end Q484.Curve
