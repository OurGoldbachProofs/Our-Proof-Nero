import Q484.Rank.PowerCoordinates

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type}
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)

def powerCoordinateMap (i : I) : B.variety.left ⟶ A.variety.left :=
  e.hom ≫ pullback.fst _ _ ≫ (π i).left

include h ha in
theorem powerCoordinateMap_apply (x : B.points) (i : I) :
    x.toMul.left ≫ powerCoordinateMap A P K B π e i =
      (powerCoordinates A P K B π h e he ha x i).toMul.left := by
  unfold powerCoordinateMap
  rw [← Category.assoc, ← Category.assoc]
  rfl

include h ha in
theorem powerCoordinateMap_symm (v : I → A.points) (i : I) :
    ((powerCoordinates A P K B π h e he ha).symm
      (fun j => A.extend K (v j))).toMul.left ≫ powerCoordinateMap A P K B π e i =
      (A.extend K (v i)).toMul.left := by
  rw [powerCoordinateMap_apply A P K B π h e he ha, AddEquiv.apply_symm_apply]

include h ha in
theorem powerCoordinateMap_zero (i : I) :
    (0 : B.points).toMul.left ≫ powerCoordinateMap A P K B π e i =
      (A.extend K 0).toMul.left := by
  rw [powerCoordinateMap_apply A P K B π h e he ha, map_zero, map_zero]
  rfl

end
end Q484.Rank
