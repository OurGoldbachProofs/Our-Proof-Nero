import Q484.JointCrystal.CurveFibreSections
import Q484.JointCrystal.CurveLocalEpi
import Q484.JointCrystal.CurveTwistDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry

variable {L : Type} [Field L] {G X Y T : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L)
    (p : G ⟶ A.variety) (n : A.variety ⟶ A.variety) [IsMonHom n]
    (u : X ⟶ G) (v : X ⟶ A.variety) (sq : IsPullback u v p n)
    (hp : curveHasSections p)
    (a : T ⟶ G)
    (ka : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ w, w ≫ a = z)
    (inc : T ⟶ X) (hi : inc ≫ u = a) (hj : inc ≫ v = 1)

include sq ka hi hj in
theorem curve_pull_kernel (U : Over (Spec (.of L))) (z : U ⟶ X)
    (hz : z ≫ v = 1) : ∃ w, w ≫ inc = z := by
  obtain ⟨w,hw⟩ := ka U (z ≫ u) (by
    rw [Category.assoc,sq.w,← Category.assoc,hz,MonObj.one_comp])
  refine ⟨w,?_⟩
  apply sq.hom_ext
  · rw [Category.assoc,hi,hw]
  · rw [Category.assoc,hj,MonObj.comp_one,hz]

noncomputable def curveTwistOfPullback {D : Type} [AddCommGroup D]
    [IsMonHom v]
    (j : T ⟶ Y) [Mono j] [IsMonHom j] (r : Y ⟶ A.variety) [IsMonHom r]
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ w, w ≫ j = z)
    (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (hf : inc ≫ f = j) (hg : inc ≫ g = j)
    (overF : f ≫ r = v) (overG : g ≫ r = v)
    (read : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D) :
    CurveTwistDiagram L D where
  X := X
  Y := Y
  A := A
  T := T
  S := T
  inclusion := inc
  j := j
  p := v
  q := r
  pe := curveLocalSectionEpi v (hp.pullback sq)
  src := curve_pull_kernel A p n u v sq a ka inc hi hj
  dst := dst
  f := f
  g := g
  kernel := hf.trans hg.symm
  quotient := overF.trans overG.symm
  v := read

end Q484.JointCrystal
