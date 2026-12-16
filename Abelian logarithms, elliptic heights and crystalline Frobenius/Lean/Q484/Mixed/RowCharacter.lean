import Q484.Mixed.ComplexCharacter
import Q484.Mixed.ComplexTorus
import Q484.Readout.AnalyticRows

namespace Q484.Mixed

open Q484.Readout

theorem row_character {A C I T : Type*} [AddCommGroup A] [AddCommGroup C] [Fintype T]
    {N : ℕ} (j : A →+ C × Additive (T → ℂˣ))
    (expE : (I → ℂ) →+ C) (u : I ⊕ T → ℂ) (Q : A)
    (hq : j Q = complexProductExp expE ((N : ℂ)⁻¹ • u))
    (label : (I ⊕ T → ZMod N) →+ A)
    (hl : ∀ w, j (label w) = periodValue (complexProductExp expE) N w)
    (x : ℕ) (w : I ⊕ T → ZMod N) (r : T → ℤ) :
    complexCharacter r (fun i => u (.inr i) * (2 * Real.pi * Complex.I)) ((x : ℂ) / N)
      (fun i => ((j (x • Q + label w)).2.toMul i : ℂ)) =
    ∏ i, ((j (label w)).2.toMul i : ℂ) ^ r i := by
  have he : (fun i => ((j (x • Q + label w)).2.toMul i : ℂ)) =
      fun i => ((j (label w)).2.toMul i : ℂ) *
        Complex.exp (((x : ℂ) / N) * (u (.inr i) * (2 * Real.pi * Complex.I))) := by
    funext i
    rw [period_row_value j (complexProductExp expE)
      (LinearEquiv.refl ℂ (I ⊕ T → ℂ)) u Q hq label hl x w, hl]
    let v := periodFraction N (fun i => ((w i).val : ℤ))
    change Complex.exp ((((x : ℂ) / N) * u (.inr i) + v (.inr i)) *
      (2 * Real.pi * Complex.I)) = Complex.exp (v (.inr i) * (2 * Real.pi * Complex.I)) * _
    rw [add_mul, mul_assoc, Complex.exp_add, mul_comm]
  rw [he]
  exact complexCharacter_eval _ _ _ _

end Q484.Mixed
