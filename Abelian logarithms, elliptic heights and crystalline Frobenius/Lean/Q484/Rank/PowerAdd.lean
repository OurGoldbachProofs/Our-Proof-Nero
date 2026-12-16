import Q484.Rank.PowerBaseChange

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj MonoidalCategory
noncomputable section

variable (P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
  (B : AbelianVariety K)
  (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
  (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)

include he in
def powerProjectionOver :
    (Over.map (fieldSpecMap ℚ K)).obj B.variety ⟶ P.variety :=
  Over.homMk (e.hom ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
    rfl)

/-- The multiplication square as an equality of scheme morphisms on B × B,
viewed over the rational base. -/
def powerMultiplicative : Prop :=
  let p := powerProjectionOver P K B e he
  let F := Over.map (fieldSpecMap ℚ K)
  let a := CartesianMonoidalCategory.fst B.variety B.variety
  let b := CartesianMonoidalCategory.snd B.variety B.variety
  F.map (a * b) ≫ p = (F.map a ≫ p) * (F.map b ≫ p)

theorem powerBaseEquiv_add (hm : powerMultiplicative P K B e he)
    (x y : B.points) :
    powerBaseEquiv P K B e he (x + y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y := by
  let p := powerProjectionOver P K B e he
  let F := Over.map (fieldSpecMap ℚ K)
  let a := CartesianMonoidalCategory.fst B.variety B.variety
  let b := CartesianMonoidalCategory.snd B.variety B.variety
  let z := CartesianMonoidalCategory.lift x.toMul y.toMul
  have ha : z ≫ a = x.toMul := CartesianMonoidalCategory.lift_fst _ _
  have hb : z ≫ b = y.toMul := CartesianMonoidalCategory.lift_snd _ _
  change F.map (a * b) ≫ p = (F.map a ≫ p) * (F.map b ≫ p) at hm
  have hw := congrArg (fun u => F.map z ≫ u) hm
  rw [← Category.assoc, ← F.map_comp, MonObj.comp_mul, ha, hb, MonObj.comp_mul,
    ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp, ha, hb] at hw
  let i : Over.mk (fieldSpecMap ℚ K) ⟶ F.obj (fieldSource K) :=
    Over.homMk (𝟙 _) (by
      rw [Category.id_comp]
      change 𝟙 _ ≫ fieldSpecMap ℚ K = fieldSpecMap ℚ K
      rw [Category.id_comp])
  have hi (w : B.points) :
      i ≫ F.map w.toMul ≫ p = (powerBaseEquiv P K B e he w).toMul := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ w.toMul.left ≫ e.hom ≫ pullback.fst _ _ =
      (w.toMul.left ≫ e.hom) ≫ pullback.fst _ _
    rw [Category.id_comp, Category.assoc]
  apply Additive.toMul.injective
  change (powerBaseEquiv P K B e he (x+y)).toMul =
    (powerBaseEquiv P K B e he x).toMul * (powerBaseEquiv P K B e he y).toMul
  rw [← hi, ← hi, ← hi, ← MonObj.comp_mul, ← hw]
  rfl

end
end Q484.Rank

