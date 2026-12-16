import Q484.JointCrystal.CurveFibreBaer
import Q484.JointCrystal.CurveBaerDiagram
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height

variable {L : Type} [Field L] {X Y G H T : Over (Spec (.of L))}
    [GrpObj G] [GrpObj H] [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L)
    (p : G ⟶ A.variety) (q : H ⟶ A.variety)
    (u : X ⟶ G) (v : X ⟶ H) (sq : IsPullback u v p q)
    (hp : curveHasSections p) (hq : curveHasSections q)
    (a : T ⟶ G) (b : T ⟶ H)
    (ka : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ w, w ≫ a = z)
    (kb : ∀ U (z : U ⟶ H), z ≫ q = 1 → ∃ w, w ≫ b = z)
    (inc : T ⨯ T ⟶ X) (hi : inc ≫ u = prod.fst ≫ a) (hj : inc ≫ v = prod.snd ≫ b)

noncomputable def curveBaerOfFibre {D : Type} [AddCommGroup D]
    [IsMonHom u] [IsMonHom v] [IsMonHom p]
    (j : T ⟶ Y) [Mono j] [IsMonHom j] (r : Y ⟶ A.variety) [IsMonHom r]
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ w, w ≫ j = z)
    (zero : j ≫ r = 1)
    (f : X ⟶ Y) (g : G ⟶ Y) (δ : H ⟶ T) [IsMonHom f] [IsMonHom g] [IsMonHom δ]
    (sum : inc ≫ f = (prod.fst * prod.snd) ≫ j)
    (left : a ≫ g = j) (right : b ≫ δ = 𝟙 T)
    (overF : f ≫ r = u ≫ p) (overG : g ≫ r = p)
    (read : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D) :
    CurveBaerDiagram L D where
  X := X
  Y := Y
  A := A
  T := T
  S := T ⨯ T
  inclusion := inc
  j := j
  p := u ≫ p
  q := r
  pe := curveLocalSectionEpi (u ≫ p) (hp.fibre hq sq)
  src := curve_fibre_kernel A p q u v sq a b ka kb inc hi hj
  dst := dst
  zero := zero
  f := f
  g := u ≫ g
  δ := v ≫ δ
  mh := curve_mon_hom_mul (u ≫ g) ((v ≫ δ) ≫ j)
  l := prod.fst
  d := prod.snd
  sum := sum
  left := by rw [← Category.assoc,hi,Category.assoc,left]
  right := by rw [← Category.assoc,hj,Category.assoc,right,Category.comp_id]
  overF := overF
  overG := by rw [Category.assoc,overG]
  v := read

end Q484.JointCrystal
