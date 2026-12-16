import Q484.Rank.BaseDescent

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
theorem reduced_field_test {T Y S : Scheme.{0}} [AlgebraicGeometry.IsReduced T]
    (a b : T ⟶ Y) (g : Y ⟶ S) [IsSeparated g] (hw : a ≫ g = b ≫ g)
    (h : ∀ (Ω : Type) [Field Ω] (x : Spec (.of Ω) ⟶ T), x ≫ a = x ≫ b) : a = b := by
  have hs : Function.Surjective (equalizer.ι a b) := by
    intro t
    let z : ↥(Spec (T.residueField t)) := (⊥ : PrimeSpectrum (T.residueField t))
    have hx : T.fromSpecResidueField t ≫ a = T.fromSpecResidueField t ≫ b :=
      h _ (T.fromSpecResidueField t)
    refine ⟨equalizer.lift (T.fromSpecResidueField t) hx z, ?_⟩
    exact (congrArg (fun u : Spec (T.residueField t) ⟶ T => u z)
      (equalizer.lift_ι (T.fromSpecResidueField t) hx)).trans
        (Scheme.fromSpecResidueField_apply t z)
  have hdom : IsDominant (equalizer.ι a b) := ⟨hs.denseRange⟩
  exact ext_of_isDominant_of_isSeparated g hw (equalizer.ι a b) (equalizer.condition _ _)

theorem base_descent_field (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (f : pullback A.variety.hom (fieldSpecMap ℚ K) ⟶ A.variety.left)
    (hw : f ≫ A.variety.hom = pullback.fst A.variety.hom (fieldSpecMap ℚ K) ≫ A.variety.hom)
    (hr : let p := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
          AlgebraicGeometry.IsReduced (pullback p p : Scheme))
    (h : let p := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
         ∀ (Ω : Type) [Field Ω] (x : Spec (.of Ω) ⟶ pullback p p),
           x ≫ pullback.fst p p ≫ f = x ≫ pullback.snd p p ≫ f) :
    ∃! g : A.variety ⟶ A.variety,
      pullback.fst A.variety.hom (fieldSpecMap ℚ K) ≫ g.left = f := by
  let p := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
  let _ : AlgebraicGeometry.IsReduced (pullback p p : Scheme) := hr
  refine base_descent_over A K f ?_ hw
  refine reduced_field_test (pullback.fst p p ≫ f) (pullback.snd p p ≫ f) A.variety.hom ?_ h
  rw [Category.assoc, Category.assoc, hw]
  rw [← Category.assoc, pullback.condition, Category.assoc]

end Q484.Rank
