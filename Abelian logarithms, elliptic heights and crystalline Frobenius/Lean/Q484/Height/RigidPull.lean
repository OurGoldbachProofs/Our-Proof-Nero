import Q484.Height.BaerDifference

namespace Q484.Height

variable {A T M Γ : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup M]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
  (N : ℕ) (P : A) (q : PullIndex N P) (base : ∀ g : Γ, g • P = P)
  (i : M →+ T) (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N M))

/-- Point-level data of rigidified extensions above the division fibre of P.
For r in this fibre, the pullback by multiplication of the extension
at r is identified with the extension at P. -/
structure RigidPull where
  H : PullIndex N P → Type
  [groupH : ∀ r, AddCommGroup (H r)]
  π : ∀ r, H r →+ A
  φ : ∀ r, nPullback N (π r) ≃+ T
  respectsBase : ∀ r x, p (φ r x) = nPullbackPr N (π r) x
  lift : ∀ g : Γ, H q →+ H (pullIndexTranslate N P base g q)
  comm : ∀ (g : Γ) h, g • π q h = π (pullIndexTranslate N P base g q) (lift g h)
  equiv : ∀ (g : Γ) x, g • φ q x = φ (pullIndexTranslate N P base g q)
    (nPullbackMap N (π q) _ (pullBaseMap g) (lift g) (comm g) x)
  baer : BaerComparison N P π φ q i e

attribute [instance] RigidPull.groupH

variable {N P q base i p e} (D : RigidPull N P q base i p e)

def RigidPull.sectionMap : killedBy N A →+ killedBy N T :=
  sectionPull N P D.π D.φ q

theorem RigidPull.right (a : killedBy N A) :
    torsionProjection N p (D.sectionMap a) = a :=
  sectionPull_right N P D.π D.φ p D.respectsBase q a

theorem RigidPull.transport (g : Γ) (a : killedBy N A) :
    torsionTranslate N g (D.sectionMap a) - D.sectionMap (torsionTranslate N g a) =
      torsionProjection N i (e (torsionTranslate N g a)
        (divisionJump N P q.val q.property base g)) :=
  sectionPull_jump N P D.π D.φ q base i e D.lift D.comm D.equiv D.baer.diff g a

end Q484.Height
