import Q484.JointCrystal.CurveFibreSections
import Q484.JointCrystal.CurveLocalEpi
import Q484.JointCrystal.CurveMonHom
import Q484.JointCrystal.CurveAffineRigid
import Q484.Height.BaerUnique

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height

variable {L : Type} [Field L] {X Y G H T : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L)
    (p : G ⟶ A.variety) (q : H ⟶ A.variety)
    (u : X ⟶ G) (v : X ⟶ H) (sq : IsPullback u v p q)
    (hp : curveHasSections p) (hq : curveHasSections q)
    (a : T ⟶ G) (b : T ⟶ H)
    (ka : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ w, w ≫ a = z)
    (kb : ∀ U (z : U ⟶ H), z ≫ q = 1 → ∃ w, w ≫ b = z)
    (inc : T ⨯ T ⟶ X) (hi : inc ≫ u = prod.fst ≫ a) (hj : inc ≫ v = prod.snd ≫ b)

include sq ka kb hi hj in
theorem curve_fibre_kernel (U : Over (Spec (.of L))) (z : U ⟶ X)
    (hz : z ≫ u ≫ p = 1) : ∃ w, w ≫ inc = z := by
  obtain ⟨l,hl⟩ := ka U (z ≫ u) (by rw [Category.assoc,hz])
  obtain ⟨d,hd⟩ := kb U (z ≫ v) (by rw [Category.assoc,← sq.w,hz])
  refine ⟨prod.lift l d,?_⟩
  apply sq.hom_ext
  · rw [Category.assoc,hi,prod.lift_fst_assoc,hl]
  · rw [Category.assoc,hj,prod.lift_snd_assoc,hd]

include sq hp hq ka kb hi hj in
theorem curve_fibre_baer [IsMonHom (u ≫ p)]
    (j : T ⟶ Y) [Mono j] [IsMonHom j] (r : Y ⟶ A.variety) [IsMonHom r]
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ w, w ≫ j = z)
    (zero : j ≫ r = 1)
    (f g : X ⟶ Y) (δ : X ⟶ T) [IsMonHom f] [IsMonHom g] [IsMonHom δ]
    (sum : inc ≫ f = (prod.fst * prod.snd) ≫ j)
    (left : inc ≫ g = prod.fst ≫ j) (right : inc ≫ δ = prod.snd)
    (overF : f ≫ r = u ≫ p) (overG : g ≫ r = u ≫ p) :
    f = g * (δ ≫ j) := by
  letI := curveLocalSectionEpi (u ≫ p) (hp.fibre hq sq)
  letI := curve_mon_hom_mul g (δ ≫ j)
  exact baer_unique inc j (u ≫ p) r
    (curve_fibre_kernel A p q u v sq a b ka kb inc hi hj) dst (curve_affine_rigid A T)
    zero f g δ prod.fst prod.snd sum left right overF overG

end Q484.JointCrystal
