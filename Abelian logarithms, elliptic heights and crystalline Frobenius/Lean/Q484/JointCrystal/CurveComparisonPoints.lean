import Q484.JointCrystal.CurveMultiplyPoints
import Q484.JointCrystal.CurveMultiplyHom

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout

variable {L : Type} [Field L] {X Y G : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj G] [IsCommMonObj G]

noncomputable def curveIsoPoints (e : X ≅ Y) [IsMonHom e.hom] :
    fieldRows X L ≃+ fieldRows Y L where
  toFun := mapFieldPoints e.hom
  invFun y := Additive.ofMul (y.toMul ≫ e.inv)
  left_inv x := by
    apply Additive.toMul.injective
    change (x.toMul ≫ e.hom) ≫ e.inv = x.toMul
    rw [Category.assoc,e.hom_inv_id,Category.comp_id]
  right_inv y := by
    apply Additive.toMul.injective
    change (y.toMul ≫ e.inv) ≫ e.hom = y.toMul
    rw [Category.assoc,e.inv_hom_id,Category.comp_id]
  map_add' := map_add (mapFieldPoints e.hom)

attribute [local instance] curve_multiply_hom
variable (A : AbelianVariety L) (N : ℕ)
    (p : G ⟶ A.variety) [IsMonHom p]
    (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p (A.multiplication (N : ℤ)))
    (e : X ≅ Y) [IsMonHom e.hom]

noncomputable def curveComparisonPoints :
    nPullback N (mapFieldPoints (L := L) p) ≃+ fieldRows Y L :=
  (curveMultiplyPoints A N p u v sq).symm.trans (curveIsoPoints e)

theorem curve_comparison_base (q : Y ⟶ A.variety) [IsMonHom q] (hOver : e.hom ≫ q = v)
    (z : nPullback N (mapFieldPoints (L := L) p)) :
    mapFieldPoints q (curveComparisonPoints A N p u v sq e z) =
      nPullbackPr N (mapFieldPoints p) z := by
  let x := (curveMultiplyPoints A N p u v sq).symm z
  have h : mapFieldPoints v x = z.val.1 := congrArg
    (fun t : nPullback N (mapFieldPoints (L := L) p) => t.val.1)
    ((curveMultiplyPoints A N p u v sq).apply_symm_apply z)
  change Additive.ofMul ((x.toMul ≫ e.hom) ≫ q) = z.val.1
  rw [Category.assoc,hOver]
  exact h

end Q484.JointCrystal


