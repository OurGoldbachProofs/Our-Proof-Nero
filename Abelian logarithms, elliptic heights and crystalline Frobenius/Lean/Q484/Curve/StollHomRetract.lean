import Q484.Curve.StollHomRank

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj TensorProduct
set_option maxHeartbeats 1200000

theorem stollHomRetract {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (B Y P : AbelianVariety k)
    (i : B.variety ⟶ P.variety) (j : Y.variety ⟶ P.variety)
    (p : P.variety ⟶ B.variety) (q : P.variety ⟶ Y.variety)
    [IsMonHom i] [IsMonHom j] [IsMonHom p] [IsMonHom q]
    (hi : i ≫ p = 𝟙 _) (hj : j ≫ q = 𝟙 _)
    [FiniteDimensional ℚ (stollHomSpace P P)] :
    FiniteDimensional ℚ (stollHomSpace B Y) := by
  let m := (mapPoints P Y q).toIntLinearMap.baseChange ℚ
  let eval : stollHomSpace P P →ₗ[ℚ] (B.points → ℚ ⊗[ℤ] Y.points) :=
    LinearMap.pi fun x => m.comp ((LinearMap.proj (mapPoints B P i x)).comp
      (stollHomSpace P P).subtype)
  have sub : stollHomSpace B Y ≤ LinearMap.range eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    let u := p ≫ f ≫ j
    have hu : IsMonHom u := by unfold u; infer_instance
    refine ⟨⟨rationalTensor P.points ∘ mapPoints P P u,
      Submodule.subset_span (show rationalTensor P.points ∘ mapPoints P P u ∈
        {v | ∃ (g : P.variety ⟶ P.variety) (_ : IsMonHom g),
          v = rationalTensor P.points ∘ mapPoints P P g} from ⟨u,hu,rfl⟩)⟩,?_⟩
    funext x
    have he : mapPoints P Y q (mapPoints P P u (mapPoints B P i x)) = mapPoints B Y f x := by
      apply Additive.toMul.injective
      change ((x.toMul ≫ i) ≫ p ≫ f ≫ j) ≫ q = x.toMul ≫ f
      rw [Category.assoc x.toMul i,← Category.assoc i,hi,Category.id_comp,
        Category.assoc,Category.assoc,hj,Category.comp_id]
    change m ((1 : ℚ) ⊗ₜ[ℤ] mapPoints P P u (mapPoints B P i x)) = _
    rw [show m ((1 : ℚ) ⊗ₜ[ℤ] mapPoints P P u (mapPoints B P i x)) =
      (1 : ℚ) ⊗ₜ[ℤ] mapPoints P Y q (mapPoints P P u (mapPoints B P i x)) by
        exact LinearMap.baseChange_tmul _ _ _,he]
    rfl
  exact FiniteDimensional.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)

end Q484.Curve
