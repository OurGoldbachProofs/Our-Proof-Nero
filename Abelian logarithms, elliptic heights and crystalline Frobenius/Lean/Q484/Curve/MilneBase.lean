import Q484.Spread.GroupExtension
import Q484.Rank.PowerBaseObject
import Q484.Geometry.Milne

namespace Q484.Curve
open Q484.Geometry Q484.Rank Q484.Spread CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem multiplication_base_change {F : Type} [Field F] (K : Type) [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (A : AbelianVariety F) (n : ℤ) :
    (baseChangeAbelian K A).multiplication n =
      (Over.pullback (fieldSpecMap F K)).map (A.multiplication n) := by
  let φ : schemePoints A.variety A.variety →+
      schemePoints (baseChangeAbelian K A).variety (baseChangeAbelian K A).variety :=
    { toFun := fun x => Additive.ofMul ((Over.pullback (fieldSpecMap F K)).map x.toMul)
      map_zero' := congrArg Additive.ofMul (Functor.map_one (Over.pullback (fieldSpecMap F K)))
      map_add' := fun x y => congrArg Additive.ofMul
        (Functor.map_mul (Over.pullback (fieldSpecMap F K)) x.toMul y.toMul) }
  have hid : φ (Additive.ofMul (𝟙 A.variety)) =
      Additive.ofMul (𝟙 (baseChangeAbelian K A).variety) :=
    congrArg Additive.ofMul ((Over.pullback (fieldSpecMap F K)).map_id A.variety)
  have h := map_zsmul φ n (Additive.ofMul (𝟙 A.variety))
  rw [hid] at h
  exact congrArg Additive.toMul h.symm

set_option backward.isDefEq.respectTransparency false in
theorem milne_base_change {F : Type} [Field F] (K : Type) [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (A : AbelianVariety F)
    (milne : A.MilneFiniteFlat) : (baseChangeAbelian K A).MilneFiniteFlat := by
  intro n hn
  obtain ⟨hf, hflat⟩ := milne n hn
  rw [multiplication_base_change]
  have sq := (baseChangeSquare (fieldSpecMap F K) (A.multiplication n)).flip
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq hf,
    MorphismProperty.of_isPullback (P := @Flat) sq hflat⟩

theorem milneBase (A : AbelianVariety ℚ) (milne : A.MilneFiniteFlat) :
    (powerBaseObject A).MilneFiniteFlat :=
  milne_base_change (AlgebraicClosure ℚ) A milne

end
end Q484.Curve
