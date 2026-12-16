import Q484.Height.CharacterPull
import Q484.Height.FibreGalois

namespace Q484.Height

variable {I Γ L A : Type} [LinearOrder I] [Group Γ] [Field L] [AddCommGroup A]
  [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)] [∀ j, DistribMulAction Γ (H j)]

/-- Pulling each one-character duality pairing to the common fibre product
gives the four hypotheses of cartier_image. -/
theorem fibrePair_laws (N : ℕ) (P : I → A)
    (π : ∀ j, H j →+ A) (ι : ∀ j, Additive Lˣ →+ H j)
    (hex : ∀ j y, π j y = 0 ↔ ∃ z, ι j z = y)
    (hp : ∀ (g : Γ) j x, π j (g • x) = g • π j x)
    (β : ∀ j : PairIndex I, killedBy N (H j) →+
      (MarkedDivision N (P j.val.2) → killedBy N (Additive Lˣ)))
    (q : I → A) (hq : ∀ j, N • q j = P j)
    (base : ∀ j, ∀ g : Γ, g • P j = P j)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (add : ∀ j y, ∀ a b : DivisionRep N (P j.val.2),
      β j y (Quotient.mk _ (addDivisionRep N (P j.val.2) a b)) =
        β j y (Quotient.mk _ a) + β j y (Quotient.mk _ b))
    (restrict : ∀ j y t, β j y (dualPureClass N (P j.val.2) t) =
      e (torsionProjection N (π j) y) t)
    (toric : ∀ j z, β j (torsionProjection N (ι j) z)
      (dualLiftClass N (P j.val.2) (q j.val.2) (hq j.val.2)) = -z)
    (equiv : ∀ (g : Γ) j y d, β j (torsionTranslate N g y)
      (markedTranslate N (P j.val.2) (base j.val.2) g d) = torsionTranslate N g (β j y d)) :
    letI := fibreGalois π hp
    let pair := characterPull N P H (fibreComponent π) β
    (∀ j y, ∀ a b : DivisionRep N (P j.val.2),
      pair j y (Quotient.mk _ (addDivisionRep N (P j.val.2) a b)) =
        pair j y (Quotient.mk _ a) + pair j y (Quotient.mk _ b)) ∧
    (∀ j y t, pair j y (dualPureClass N (P j.val.2) t) =
      e (pureAt N j.val.1 (torsionProjection N (fibreProjection π) y)) t) ∧
    (∀ j z, pair j (torsionProjection N (fibreInjection π ι hex) z)
      (dualLiftClass N (P j.val.2) (q j.val.2) (hq j.val.2)) = -pureAt N j z) ∧
    (∀ (g : Γ) j y d, pair j (torsionTranslate N g y)
      (markedTranslate N (P j.val.2) (base j.val.2) g d) = torsionTranslate N g (pair j y d)) := by
  letI := fibreGalois π hp
  exact characterPull_laws N P H (fibreComponent π) β (fibreInjection π ι hex)
    (fibreProjection π) ι π q hq base e (fibreComponent_projection π)
    (fun _ _ => rfl) (fun g j y => fibreComponent_smul π hp g y j)
    add restrict toric equiv

end Q484.Height

