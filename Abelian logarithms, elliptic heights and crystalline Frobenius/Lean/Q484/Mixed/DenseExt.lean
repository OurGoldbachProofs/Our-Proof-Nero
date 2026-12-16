import Q484.Geometry.Zariski

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Mixed
open Q484.Geometry

/-- Test maps with dense supports detect equality into a separated target. -/
theorem denseExtOver {B : Scheme} {S X Y : Over B}
    [IsReduced X.left] [IsSeparated Y.hom] (f g : X ⟶ Y)
    {I : Type*} (x : I → (S ⟶ X)) (s : I → S.left)
    (hd : DenseRange (fun i => (x i).left (s i)))
    (h : ∀ i, x i ≫ f = x i ≫ g) : f = g := by
  have dom : IsDominant (equalizer.ι f g).left := by
    constructor
    intro z
    refine closure_mono ?_ (hd z)
    rintro _ ⟨i, rfl⟩
    refine ⟨(equalizer.lift (x i) (h i)).left (s i), ?_⟩
    exact congrArg (fun p : S ⟶ X => p.left (s i)) (equalizer.lift_ι (x i) (h i))
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated Y.hom ((Over.w f).trans (Over.w g).symm)
    (equalizer.ι f g).left
    (congrArg (fun p : equalizer f g ⟶ Y => p.left) (equalizer.condition f g))

theorem denseExt {K : Type*} [Field K] {X Y : Over (Spec (.of K))}
    [IsReduced X.left] [IsSeparated Y.hom] (f g : X ⟶ Y)
    {I : Type*} (x : I → (fieldSource K ⟶ X))
    (hd : DenseRange (fun i => pointSupport X (x i)))
    (h : ∀ i, x i ≫ f = x i ≫ g) : f = g :=
  denseExtOver f g x (fun _ => (⊥ : PrimeSpectrum K)) hd h

end Q484.Mixed
