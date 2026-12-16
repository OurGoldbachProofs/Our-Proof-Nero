import Q484.Height.BaerDifference
import Q484.Readout.SchemeGrid

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] {G H X A : Over (Spec (.of L))}
  [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
  [GrpObj X] [IsCommMonObj X] [GrpObj A] [IsCommMonObj A]
  (p : G ⟶ A) (q : H ⟶ A) (u : X ⟶ G) (v : X ⟶ H)
  [IsMonHom p] [IsMonHom q] [IsMonHom u] [IsMonHom v]
  (sq : IsPullback u v p q)

def curveBaerPoints : fieldRows X L ≃+
    baerFibre (mapFieldPoints (L := L) p) (mapFieldPoints (L := L) q) where
  toFun x := ⟨(mapFieldPoints u x, mapFieldPoints v x), by
    change mapFieldPoints p (mapFieldPoints u x) = mapFieldPoints q (mapFieldPoints v x)
    apply Additive.toMul.injective
    change (x.toMul ≫ u) ≫ p = (x.toMul ≫ v) ≫ q
    rw [Category.assoc,Category.assoc,sq.w]⟩
  invFun y := Additive.ofMul (sq.lift y.val.1.toMul y.val.2.toMul
    (show y.val.1.toMul ≫ p = y.val.2.toMul ≫ q from y.property))
  left_inv x := by
    apply Additive.toMul.injective
    apply sq.hom_ext
    · exact sq.lift_fst _ _ _
    · exact sq.lift_snd _ _ _
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · apply Additive.toMul.injective
      exact sq.lift_fst _ _ _
    · apply Additive.toMul.injective
      exact sq.lift_snd _ _ _
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (map_add (mapFieldPoints u) x y) (map_add (mapFieldPoints v) x y)

@[simp] theorem curveBaerPoints_fst (x : fieldRows X L) :
    (curveBaerPoints p q u v sq x).val.1 = mapFieldPoints u x := rfl

@[simp] theorem curveBaerPoints_snd (x : fieldRows X L) :
    (curveBaerPoints p q u v sq x).val.2 = mapFieldPoints v x := rfl

end
end Q484.JointCrystal
