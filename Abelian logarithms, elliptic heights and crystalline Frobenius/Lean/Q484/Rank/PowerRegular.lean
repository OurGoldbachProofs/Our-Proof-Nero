import Q484.Rank.GeometricEnds
import Q484.Rank.PowerCoordinates
import Q484.Rank.GeomRows

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type} [DecidableEq I]
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)

theorem regular_component
    (q : (I → A.pointsOver K) →+ (I → A.pointsOver K))
    (f : B.variety ⟶ B.variety)
    (hf : ∀ x : B.points, q (powerCoordinates A P K B π h e he ha x) =
      powerCoordinates A P K B π h e he ha (Additive.ofMul (x.toMul ≫ f)))
    (i j : I)
    (hj : ∃ a : pullback A.variety.hom (fieldSpecMap ℚ K) ⟶ B.variety.left,
      a ≫ B.variety.hom = pullback.snd _ _ ∧ ∀ x : A.pointsOver K,
      baseLift A K x ≫ a = ((powerCoordinates A P K B π h e he ha).symm
        (fun k => if j = k then x else 0)).toMul.left) :
    rowComponent ((detectorProjection i).comp q) j ∈ geometricEndomorphisms A K := by
  obtain ⟨a, hw, hinc⟩ := hj
  let u := a ≫ f.left ≫ e.hom ≫ pullback.fst _ _ ≫ (π i).left
  have hu : u ≫ A.variety.hom = (baseOver A K).hom := by
    unfold u
    simp only [Category.assoc, Over.w, pullback.condition]
    rw [← Category.assoc e.hom, he, ← Category.assoc f.left, Over.w, ← Category.assoc, hw]
    rfl
  refine ⟨Additive.ofMul (Over.homMk u hu), fun x => ?_⟩
  let b := powerCoordinates A P K B π h e he ha
  let y : I → A.pointsOver K := fun k => if j = k then x else 0
  have hq : q y = b (Additive.ofMul ((b.symm y).toMul ≫ f)) := by
    have hy : q (b (b.symm y)) = _ := hf (b.symm y)
    rwa [AddEquiv.apply_symm_apply] at hy
  change q y i = _
  rw [hq]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change ((((b.symm y).toMul.left ≫ f.left) ≫ e.hom) ≫ pullback.fst _ _) ≫ (π i).left =
    baseLift A K x ≫ u
  unfold u
  rw [← Category.assoc (baseLift A K x) a, hinc]
  simp only [Category.assoc, y, b]

end Q484.Rank

