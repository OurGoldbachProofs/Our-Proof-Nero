import Mathlib

namespace Q484.Crystal
open HahnSeries

theorem trace_local_denominator {L U : Type*} [Field L] [Field U] [Algebra L U]
    (R : Subalgebra L U) (m : Ideal R) (f : U →ₐ[L] LaurentSeries L)
    (residue : ∀ a : R, a ∈ m ↔ (f (a : U)).coeff 0 = 0)
    (regular : ∀ a : R, 0 ≤ (f (a : U)).order)
    (valuation : ∀ w : U, (∃ d : R, d ∉ m ∧ (d : U)*w ∈ R) ∨
      (∃ d : R, d ∉ m ∧ (d : U)*w⁻¹ ∈ R))
    (w : U) (hw : 0 ≤ (f w).order) : ∃ d : R, d ∉ m ∧ (d : U)*w ∈ R := by
  by_cases he : w = 0
  · subst w
    rcases valuation 0 with h|h
    · exact h
    · simpa only [inv_zero] using h
  rcases valuation w with h|⟨d,hd,h⟩
  · exact h
  let t : R := ⟨(d : U)*w⁻¹,h⟩
  have ht : (t : U)*w = d := by
    change (d : U)*w⁻¹*w = d
    rw [mul_assoc,inv_mul_cancel₀ he,mul_one]
  refine ⟨t,?_,by rw [ht]; exact d.property⟩
  intro hm
  apply hd
  rw [residue,← ht,map_mul]
  have hn := (residue t).mp hm
  by_cases et : f (t : U) = 0
  · rw [et,zero_mul,coeff_zero]
  by_cases ew : f w = 0
  · rw [ew,mul_zero,coeff_zero]
  have hp : 0 < (f (t : U)).order := by
    refine lt_of_le_of_ne (regular t) ?_
    intro e
    rw [e] at hn
    exact et (coeff_order_eq_zero.mp hn)
  apply coeff_eq_zero_of_lt_order
  rw [order_mul et ew]
  omega

def traceAffineValuations {P L U : Type*} [Field L] [Field U] [Algebra L U]
    (F : P → U →ₐ[L] LaurentSeries L) (R : Subalgebra L U) : Prop :=
  ∀ m : Ideal R, m.IsMaximal → ∃ q : P,
    (∀ a : R, a ∈ m ↔ (F q (a : U)).coeff 0 = 0) ∧
    (∀ a : R, 0 ≤ (F q (a : U)).order) ∧
    (∀ w : U, (∃ d : R, d ∉ m ∧ (d : U)*w ∈ R) ∨
      (∃ d : R, d ∉ m ∧ (d : U)*w⁻¹ ∈ R))

end Q484.Crystal

