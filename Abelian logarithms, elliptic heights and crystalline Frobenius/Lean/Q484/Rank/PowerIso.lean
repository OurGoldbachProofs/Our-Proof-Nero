import Q484.Rank.PowerAdd
import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

variable (P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K)
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)

theorem power_iso_origin (hm : powerMultiplicative P K B e he) :
    B.origin.left ≫ (e.hom ≫ pullback.fst _ _) = fieldSpecMap ℚ K ≫ P.origin.left := by
  let f : B.points ≃+ P.pointsOver K :=
    { toEquiv := powerBaseEquiv P K B e he
      map_add' := powerBaseEquiv_add P K B e he hm }
  have hz : f 0 = P.extend K 0 := (map_zero f).trans (map_zero (P.extend K)).symm
  rw [← Category.assoc]
  exact congrArg (fun x : P.pointsOver K => x.toMul.left) hz

include he in
theorem power_iso_pullback :
    IsPullback (e.hom ≫ pullback.fst _ _) B.variety.hom P.variety.hom (fieldSpecMap ℚ K) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl he
  rw [Category.assoc, pullback.condition, ← Category.assoc, he]

end Q484.Rank
