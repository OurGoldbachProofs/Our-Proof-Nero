import Q484.JointCrystal.CurveBaerPoints
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout

variable {L : Type} [Field L] {G H X A Y : Over (Spec (.of L))}
    [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    [GrpObj X] [IsCommMonObj X] [GrpObj A] [IsCommMonObj A]
    [GrpObj Y] [IsCommMonObj Y]
    (p : G ⟶ A) (q : H ⟶ A) (u : X ⟶ G) (v : X ⟶ H)
    [IsMonHom p] [IsMonHom q] [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p q) (f : X ⟶ Y) [IsMonHom f]

noncomputable def curveBaerPointSum :
    baerFibre (mapFieldPoints (L := L) p) (mapFieldPoints (L := L) q) →+ fieldRows Y L :=
  (mapFieldPoints f).comp (curveBaerPoints p q u v sq).symm.toAddMonoidHom

theorem curve_baer_point_base (r : Y ⟶ A) [IsMonHom r] (hOver : f ≫ r = u ≫ p)
    (z : baerFibre (mapFieldPoints (L := L) p) (mapFieldPoints (L := L) q)) :
    mapFieldPoints r (curveBaerPointSum p q u v sq f z) = mapFieldPoints p z.val.1 := by
  let x := (curveBaerPoints p q u v sq).symm z
  have h : mapFieldPoints u x = z.val.1 := congrArg
    (fun t : baerFibre (mapFieldPoints (L := L) p) (mapFieldPoints (L := L) q) => t.val.1)
    ((curveBaerPoints p q u v sq).apply_symm_apply z)
  change Additive.ofMul ((x.toMul ≫ f) ≫ r) = _
  rw [Category.assoc,hOver,← Category.assoc]
  exact congrArg (mapFieldPoints p) h

end Q484.JointCrystal


