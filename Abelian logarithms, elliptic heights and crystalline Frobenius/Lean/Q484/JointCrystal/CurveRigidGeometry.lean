import Q484.JointCrystal.CurveTwistDiagram
import Q484.JointCrystal.CurveRationalFrame
import Q484.JointCrystal.CurveBaerDiagram
import Q484.Height.RigidFrame

namespace Q484.JointCrystal
open Q484.Height
variable {A T L Γ : Type} [AddCommGroup A] [AddCommGroup T] [Field L]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
  (N : ℕ) (P : A) (q : PullIndex N P) (base : ∀ g : Γ, g • P = P)
  (i : Additive Lˣ →+ T) (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

structure CurveRigidGeometry where
  H : PullIndex N P → Type
  [groupH : ∀ r, AddCommGroup (H r)]
  π : ∀ r, H r →+ A
  φ : ∀ r, nPullback N (π r) ≃+ T
  respectsBase : ∀ r x, p (φ r x) = nPullbackPr N (π r) x
  lift : ∀ g : Γ, H q →+ H (pullIndexTranslate N P base g q)
  comm : ∀ (g : Γ) h, g • π q h = π (pullIndexTranslate N P base g q) (lift g h)
  twist : Γ → CurveTwistDiagram L T
  conjugate : ∀ (g : Γ) x, (twist g).Evaluates (g • φ q x) (φ (pullIndexTranslate N P base g q)
    (nPullbackMap N (π q) _ (pullBaseMap g) (lift g) (comm g) x))
  K : killedBy N A → Type
  [grp : ∀ t, AddCommGroup (K t)]
  s : ∀ t, K t →+ A
  ψ : ∀ t, nPullback N (s t) ≃+ (A × Additive Lˣ)
  overBase : ∀ t x, (ψ t x).1 = nPullbackPr N (s t) x
  rational : ∀ t, CurveRationalFrame N (s t) (ψ t) (fun a => e a (-t))
  F : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val →
    baerFibre (π q) (s t) →+ H r
  overSum : ∀ r t h z, π r (F r t h z) = π q z.val.1
  diagram : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val → CurveBaerDiagram L T
  coordinates : ∀ r t h (a : A) (z : baerFibre (π q) (s t)) (ha : N • a = π q z.val.1),
    (diagram r t h).Evaluates (φ r (baerPoint N (π r) a (F r t h z) (ha.trans (overSum r t h z).symm)))
      (φ q (baerPoint N (π q) a z.val.1 ha))
        (i (ψ t (baerPoint N (s t) a z.val.2 (ha.trans z.property))).2)

attribute [instance] CurveRigidGeometry.groupH CurveRigidGeometry.grp

variable {N P q base i p e}
noncomputable def CurveRigidGeometry.toFrame [Infinite A] (C : CurveRigidGeometry N P q base i p e) :
    RigidFrame N P q base i p e where
  H := C.H
  groupH := C.groupH
  π := C.π
  φ := C.φ
  respectsBase := C.respectsBase
  lift := C.lift
  comm := C.comm
  equiv := fun g x => (C.twist g).eq (C.conjugate g x)
  baer := {
    K := C.K
    grp := C.grp
    s := C.s
    ψ := C.ψ
    overBase := C.overBase
    frame := fun t => (C.rational t).evaluate N (C.s t) (C.ψ t) (fun a => e a (-t)) (C.overBase t)
    F := C.F
    base := C.overSum
    compat := fun r t h a z ha => (C.diagram r t h).add (C.coordinates r t h a z ha) }

end Q484.JointCrystal




