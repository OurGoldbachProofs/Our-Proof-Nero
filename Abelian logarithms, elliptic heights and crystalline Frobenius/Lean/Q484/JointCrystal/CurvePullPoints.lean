import Q484.JointCrystal.CurveTwistOfPullback
import Q484.JointCrystal.CurvePushPoints
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout
variable {L : Type} [Field L] {X G A : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
    (N : ℕ) (p : G ⟶ A) (n : A ⟶ A) [IsMonHom p] [IsMonHom n]
    (u : X ⟶ G) (v : X ⟶ A) [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p n)
    (hn : ∀ z : fieldRows A L, mapFieldPoints n z = N • z)

noncomputable def curvePullPoints :
    fieldRows X L ≃+ nPullback N (mapFieldPoints (L := L) p) where
  toFun x := ⟨(mapFieldPoints v x,mapFieldPoints u x),by
    change N • mapFieldPoints v x = mapFieldPoints p (mapFieldPoints u x)
    rw [← hn]
    change Additive.ofMul ((x.toMul ≫ v) ≫ n) = Additive.ofMul ((x.toMul ≫ u) ≫ p)
    rw [Category.assoc,Category.assoc,sq.w]⟩
  invFun y := Additive.ofMul (sq.lift y.val.2.toMul y.val.1.toMul (by
    have h : N • y.val.1 = mapFieldPoints p y.val.2 := y.property
    rw [← hn] at h
    exact congrArg Additive.toMul h.symm))
  left_inv x := by
    apply Additive.toMul.injective
    apply sq.hom_ext
    · exact sq.lift_fst _ _ _
    · exact sq.lift_snd _ _ _
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · apply Additive.toMul.injective
      exact sq.lift_snd _ _ _
    · apply Additive.toMul.injective
      exact sq.lift_fst _ _ _
  map_add' x y := Subtype.ext (Prod.ext (map_add (mapFieldPoints v) x y)
    (map_add (mapFieldPoints u) x y))

end Q484.JointCrystal
