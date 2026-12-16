import Q484.Height.EllipticLift
import Q484.Height.FiniteMixed
import Q484.Height.RootBasis
import Q484.Height.MarkedCoordinates

namespace Q484.Height

variable {E A I J L : Type} [AddCommGroup E] [AddCommGroup A] [Field L]
  [IsAlgClosed L] (N : ℕ)

def columnDivisionFibre (R Q : E) (hQ : N • Q = R) :
    {x : E // N • x = R} ≃ killedBy N E where
  toFun x := ⟨x.val - Q, by
    change N • (x.val - Q) = 0
    rw [smul_sub, x.property, hQ, sub_self]⟩
  invFun z := ⟨z.val + Q, by
    rw [smul_add, show N • z.val = 0 from z.property, hQ, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val Q)
  right_inv z := Subtype.ext (add_sub_cancel_right z.val Q)

theorem column_division_exists (hN : 0 < N)
    (i : (J → Additive Lˣ) →+ E) (p : E →+ (I → A))
    (hp : Function.Surjective p) (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun x : A => N • x)) (R : E) :
    ∃ Q : E, N • Q = R := by
  choose q hq using fun j => div (p R j)
  obtain ⟨Q, hQ, _⟩ := lift_division_point N i p hp exactness
    (splitTorus_divisible N hN) R q (funext hq)
  exact ⟨Q, hQ⟩

theorem column_division_finite [NeZero N] (R Q : E) (hQ : N • Q = R)
    [Finite (killedBy N E)] :
    Finite {x : E // N • x = R} ∧ Finite (MarkedDivision N R) :=
  ⟨Finite.of_injective _ (columnDivisionFibre N R Q hQ).injective,
    Finite.of_injective _ (markedCoordinates N R Q hQ).injective⟩

theorem column_division [Finite I] [Finite J] [CharZero L] [NeZero N]
    (i : (J → Additive Lˣ) →+ E) (p : E →+ (I → A))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun x : A => N • x)) [Finite (killedBy N A)] (R : E) :
    (∃ Q : E, N • Q = R) ∧ Finite {x : E // N • x = R} ∧ Finite (MarkedDivision N R) := by
  classical
  letI : Finite (killedBy N (J → Additive Lˣ)) :=
    Finite.of_injective _ (coordinateKilledBy N J (rootBasis N L)).injective
  letI : Finite (killedBy N (I → A)) :=
    Finite.of_injective _ (coordinateKilledBy N I (AddEquiv.refl (killedBy N A))).injective
  letI := finite_mixed_torsion N i p hi exactness
  obtain ⟨Q, hQ⟩ := column_division_exists N (NeZero.pos N) i p hp exactness div R
  exact ⟨⟨Q, hQ⟩, column_division_finite N R Q hQ⟩

end Q484.Height

