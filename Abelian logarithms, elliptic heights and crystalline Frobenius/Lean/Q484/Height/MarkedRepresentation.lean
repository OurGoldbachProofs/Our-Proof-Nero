import Q484.Height.MarkedDivision

namespace Q484.Height

variable {E A V Γ : Type*} [AddCommGroup E] [AddCommGroup A] [AddCommGroup V]
  [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A]
  (N : ℕ) (P : E) (fixed : ∀ g : Γ, g • P = P)

theorem markedTranslate_one (a : MarkedDivision N P) :
    markedTranslate N P fixed 1 a = a := by
  refine Quotient.inductionOn a ?_
  intro x
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change x.1 = x.1 + (0 : ℤ) * N
    simp
  · change x.2.val = (1 : Γ) • x.2.val + (0 : ℤ) • P
    simp

theorem markedTranslate_mul (g h : Γ) (a : MarkedDivision N P) :
    markedTranslate N P fixed (g*h) a =
      markedTranslate N P fixed g (markedTranslate N P fixed h a) := by
  refine Quotient.inductionOn a ?_
  intro x
  apply Quotient.sound
  refine ⟨0,?_,?_⟩
  · change x.1 = x.1 + (0 : ℤ) * N
    simp
  · change g • h • x.2.val = (g*h) • x.2.val + (0 : ℤ) • P
    simp [mul_smul]

def markedRepresentation : Γ →* Equiv.Perm (MarkedDivision N P) where
  toFun g := {
    toFun := markedTranslate N P fixed g
    invFun := markedTranslate N P fixed g⁻¹
    left_inv := fun a => by rw [← markedTranslate_mul, inv_mul_cancel, markedTranslate_one]
    right_inv := fun a => by rw [← markedTranslate_mul, mul_inv_cancel, markedTranslate_one] }
  map_one' := Equiv.ext (markedTranslate_one N P fixed)
  map_mul' g h := Equiv.ext (markedTranslate_mul N P fixed g h)

end Q484.Height
