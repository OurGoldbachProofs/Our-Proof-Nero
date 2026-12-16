import Q484.JointCrystal.CurveAffineRigid
import Q484.Height.BaerUnique

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry

variable {L A D : Type} [Field L] [AddCommGroup A] [AddCommGroup D]

/-- Geometric comparison on the common pullback over the algebraic closure.
The conjugate of the first isomorphism and the second isomorphism
agree separately on the kernel and on the quotient. -/
structure CurveTwistDiagram (L D : Type) [Field L] [AddCommGroup D] where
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

  f : X ⟶ Y
  g : X ⟶ Y
  [fh : IsMonHom f]
  [gh : IsMonHom g]
  kernel : inclusion ≫ f = inclusion ≫ g
  quotient : f ≫ q = g ≫ q
  v : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D

namespace CurveTwistDiagram
attribute [instance] gx cx gy cy affine gt ct jm jh pe ph qh fh gh

def Evaluates (C : CurveTwistDiagram L D) (a b : D) : Prop :=
  ∃ x : schemePoints C.X (Over.mk (fieldSpecMap L L)),
    C.v (mapFieldPoints C.f x) = a ∧ C.v (mapFieldPoints C.g x) = b

theorem eq (C : CurveTwistDiagram L D) {a b : D} (h : C.Evaluates a b) : a = b := by
  obtain ⟨x,ha,hb⟩ := h
  rw [← ha, ← hb]
  exact extension_points C.inclusion C.j C.p C.q C.src C.dst (curve_affine_rigid C.A C.T) C.f C.g C.kernel
    C.quotient (fun _ : Unit => x) C.v ()

end CurveTwistDiagram
end Q484.JointCrystal


