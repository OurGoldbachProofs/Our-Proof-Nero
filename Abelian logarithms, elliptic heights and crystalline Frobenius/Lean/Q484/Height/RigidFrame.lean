import Q484.Height.RigidPull
import Q484.Height.BaerFrame

namespace Q484.Height

variable {A T L Γ : Type} [AddCommGroup A] [AddCommGroup T] [Field L]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
  (N : ℕ) (P : A) (q : PullIndex N P) (base : ∀ g : Γ, g • P = P)
  (i : Additive Lˣ →+ T) (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

/-- Point-level data of rigidified extensions above the division fibre of P.
For r in this fibre, the pullback by multiplication of the extension
at r is identified with the extension at P. -/
structure RigidFrame where
  H : PullIndex N P → Type
  [groupH : ∀ r, AddCommGroup (H r)]
  π : ∀ r, H r →+ A
  φ : ∀ r, nPullback N (π r) ≃+ T
  respectsBase : ∀ r x, p (φ r x) = nPullbackPr N (π r) x
  lift : ∀ g : Γ, H q →+ H (pullIndexTranslate N P base g q)
  comm : ∀ (g : Γ) h, g • π q h = π (pullIndexTranslate N P base g q) (lift g h)
  equiv : ∀ (g : Γ) x, g • φ q x = φ (pullIndexTranslate N P base g q)
    (nPullbackMap N (π q) _ (pullBaseMap g) (lift g) (comm g) x)
  baer : BaerFrame N P π φ q i e

attribute [instance] RigidFrame.groupH

variable {N P q base i p e}

def RigidFrame.toRigidPull (D : RigidFrame N P q base i p e) :
    RigidPull N P q base i p e where
  H := D.H
  groupH := D.groupH
  π := D.π
  φ := D.φ
  respectsBase := D.respectsBase
  lift := D.lift
  comm := D.comm
  equiv := D.equiv
  baer := D.baer.toComparison

end Q484.Height
