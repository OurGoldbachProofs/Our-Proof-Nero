import Mathlib

namespace Q484.JointCrystal

variable {G : Type*} [AddCommGroup G]

theorem curveBoxOutsideDouble (N : ℕ) (hN : 0 < N)
    (h : Nat.card {P : G // N • P = 0} = N^2)
    (h₂ : Nat.card {P : G // (2*N) • P = 0} = (2*N)^2) :
    ∃ R : G, (2*N) • R = 0 ∧ N • R ≠ 0 := by
  by_contra! hall
  let e : {P : G // (2*N) • P = 0} ≃ {P : G // N • P = 0} :=
    { toFun := fun x => ⟨x.val,hall x.val x.property⟩
      invFun := fun y => ⟨y.val,by rw [mul_smul,y.property,smul_zero]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Nat.card_congr e
  rw [h₂,h,mul_pow] at he
  have hp : 0 < N^2 := pow_pos hN 2
  omega

theorem curveBoxOutside (N : ℕ) (hN : 0 < N)
    (h : Nat.card {P : G // N • P = 0} = N^2)
    (h₂ : Nat.card {P : G // (2*N) • P = 0} = (2*N)^2) :
    ∃ R : G, N • R ≠ 0 := by
  obtain ⟨R,_,hr⟩ := curveBoxOutsideDouble N hN h h₂
  exact ⟨R,hr⟩

end Q484.JointCrystal
