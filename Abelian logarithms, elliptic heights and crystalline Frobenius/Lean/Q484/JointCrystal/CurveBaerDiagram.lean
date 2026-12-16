import Q484.JointCrystal.CurveAffineRigid
import Q484.Height.BaerUnique

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry

variable {L A D : Type} [Field L] [AddCommGroup A] [AddCommGroup D]

/-- Geometric comparison on the common pullback over the algebraic closure.
The three arrows are specified separately by their maps on the kernel and base. -/
structure CurveBaerDiagram (L D : Type) [Field L] [AddCommGroup D] where
  X : Over (Spec (.of L))
  Y : Over (Spec (.of L))
  A : AbelianVariety L
  T : Over (Spec (.of L))
  S : Over (Spec (.of L))
  [gx : GrpObj X]
  [cx : IsCommMonObj X]
  [gy : GrpObj Y]
  [cy : IsCommMonObj Y]
  [affine : IsAffine T.left]

  [gt : GrpObj T]
  [ct : IsCommMonObj T]
  inclusion : S ⟶ X
  j : T ⟶ Y
  [jm : Mono j]
  [jh : IsMonHom j]
  p : X ⟶ A.variety
  q : Y ⟶ A.variety
  [pe : EffectiveEpi p.left]
  [ph : IsMonHom p]
  [qh : IsMonHom q]
  src : ∀ U (a : U ⟶ X), a ≫ p = 1 → ∃ b, b ≫ inclusion = a
  dst : ∀ U (a : U ⟶ Y), a ≫ q = 1 → ∃ b, b ≫ j = a

  zero : j ≫ q = 1
  f : X ⟶ Y
  g : X ⟶ Y
  δ : X ⟶ T
  [fh : IsMonHom f]
  [gh : IsMonHom g]
  [dh : IsMonHom (δ ≫ j)]
  [mh : IsMonHom (g * (δ ≫ j))]
  l : S ⟶ T
  d : S ⟶ T
  sum : inclusion ≫ f = (l * d) ≫ j
  left : inclusion ≫ g = l ≫ j
  right : inclusion ≫ δ = d
  overF : f ≫ q = p
  overG : g ≫ q = p
  v : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D

namespace CurveBaerDiagram
attribute [instance] gx cx gy cy affine gt ct jm jh pe ph qh fh gh dh mh

def Evaluates (C : CurveBaerDiagram L D) (a b c : D) : Prop :=
  ∃ x : schemePoints C.X (Over.mk (fieldSpecMap L L)),
    C.v (mapFieldPoints C.f x) = a ∧ C.v (mapFieldPoints C.g x) = b ∧
    C.v (mapFieldPoints (C.δ ≫ C.j) x) = c

theorem add (C : CurveBaerDiagram L D) {a b c : D} (h : C.Evaluates a b c) :
    a = b + c := by
  obtain ⟨x,ha,hb,hc⟩ := h
  have hu := baer_unique C.inclusion C.j C.p C.q C.src C.dst (curve_affine_rigid C.A C.T) C.zero C.f C.g C.δ
    C.l C.d C.sum C.left C.right C.overF C.overG
  have he : mapFieldPoints C.f x =
      mapFieldPoints C.g x + mapFieldPoints (C.δ ≫ C.j) x := by
    change Additive.ofMul (x.toMul ≫ C.f) = _
    rw [hu]
    exact map_add (restrictPoints C.Y x.toMul) (Additive.ofMul C.g) (Additive.ofMul (C.δ ≫ C.j))
  rw [← ha, he, map_add, hb, hc]

end CurveBaerDiagram
end Q484.JointCrystal

