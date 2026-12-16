import Mathlib

namespace Q484.Height

variable {E I : Type*} [AddCommGroup E] [Fintype I]

/-- Rational independence modulo torsion upgrades to independence over
a quadratic order. The discriminant is allowed to be any nonzero integer.
Each coefficient in the integral basis is represented separately. -/
theorem cm_independent_mod_torsion (P : I → E)
    (independent : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 →
      m • (∑ i, a i • P i) = 0 → a = 0)
    (θ θbar conjugation : E →+ E) (D : ℤ) (hD : D ≠ 0)
    (disc : ∀ y, (θ - θbar) ((θ - θbar) y) = D • y)
    (fixed : ∀ i, conjugation (P i) = P i)
    (conj : ∀ i, conjugation (θ (P i)) = θbar (P i))
    (a b : I → ℤ) (m : ℤ) (hm : m ≠ 0)
    (relation : m • (∑ i, (a i • P i + b i • θ (P i))) = 0) :
    a = 0 ∧ b = 0 := by
  have hc := congrArg conjugation relation
  simp only [map_zsmul,map_sum,map_add,fixed,conj,map_zero] at hc
  have hd : m • ((θ - θbar) (∑ i, b i • P i)) = 0 := by
    rw [map_sum]
    simp only [map_zsmul,AddMonoidHom.sub_apply,smul_sub,Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib,smul_add] at relation hc
    exact sub_eq_zero.mpr (add_left_cancel (relation.trans hc.symm))
  have hb : b = 0 := by
    apply independent b (m * D) (mul_ne_zero hm hD)
    have h := congrArg (θ - θbar) hd
    rw [map_zsmul,disc,map_zero] at h
    rw [mul_smul]
    exact h
  subst b
  exact ⟨independent a m hm (by simpa using relation),rfl⟩

theorem cm_discriminant (θ θbar : E →+ E) (t d : ℤ)
    (trace : ∀ y, θbar y = t • y - θ y)
    (norm : ∀ y, θ (θ y) = t • θ y - d • y) (y : E) :
    (θ - θbar) ((θ - θbar) y) = (t^2 - 4*d) • y := by
  simp only [AddMonoidHom.sub_apply,trace,map_sub,map_zsmul,norm,smul_sub,
    sub_smul,pow_two,mul_smul]
  abel

end Q484.Height

