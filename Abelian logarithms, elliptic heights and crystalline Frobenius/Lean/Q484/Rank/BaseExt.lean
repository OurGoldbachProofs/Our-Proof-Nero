import Q484.Rank.BaseAction

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

theorem base_ext (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    [AlgebraicGeometry.IsReduced (baseOver A K).left]
    (hd : Dense (Set.range (baseSupport A K)))
    (u v : schemePoints A.variety (baseOver A K))
    (h : ∀ x : A.pointsOver K, restrictPoints A.variety (baseSection A K x) u =
      restrictPoints A.variety (baseSection A K x) v) : u = v := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  have hdom : IsDominant (equalizer.ι u.toMul.left v.toMul.left) := by
    refine ⟨hd.mono ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : baseLift A K x ≫ u.toMul.left = baseLift A K x ≫ v.toMul.left :=
      congrArg (fun w : A.pointsOver K => w.toMul.left) (h x)
    refine ⟨equalizer.lift (baseLift A K x) hx (⊥ : PrimeSpectrum K), ?_⟩
    exact congrArg (fun g : Spec (.of K) ⟶ (baseOver A K).left =>
      g (⊥ : PrimeSpectrum K)) (equalizer.lift_ι (baseLift A K x) hx)
  exact ext_of_isDominant_of_isSeparated A.variety.hom
    ((Over.w u.toMul).trans (Over.w v.toMul).symm)
    (equalizer.ι u.toMul.left v.toMul.left) (equalizer.condition _ _)

end Q484.Rank
