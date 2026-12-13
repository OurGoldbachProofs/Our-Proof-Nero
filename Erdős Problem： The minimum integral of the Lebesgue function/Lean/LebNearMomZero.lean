import LebNearBase
namespace Leb
variable {n : ℕ}

theorem sumQuotient_of_fraction (x : Fin n → ℝ) (t : ℝ)
    (h : G x t 0 = cis (-2*n*t) + Complex.I * cis (-(n*t)) *
      ∑ j, (quotient x j t : ℂ) / (1 - cis (phi x j + t/2) * (0:ℝ))) :
    (∑ j, quotient x j t) = 2 * Real.sin (n*t) := by
  have nz : F x 0 ≠ 0 := by
    unfold F
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by simp [cis, Complex.exp_ne_zero]
  have zero : G x t 0 = 1 := by simp [G, div_self nz]
  simp only [zero, Complex.ofReal_zero, mul_zero, sub_zero, div_one] at h
  have cancel : cis (n*t) * cis (-(n*t)) = 1 := by
    simp [cis, ← Complex.exp_add]
  have shift : cis (n*t) * cis (-2*n*t) = cis (-(n*t)) := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have dif : cis (n*t) - cis (-(n*t)) = Complex.I * (2 * Complex.sin ((n*t : ℝ) : ℂ)) := by
    simp only [cis, Complex.ofReal_neg, neg_mul, Complex.sin]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← dif]
  have e := congrArg (fun y => cis (n*t)*y) h
  rw [mul_one, mul_add, shift, ← mul_assoc, mul_left_comm (cis (n*t)) Complex.I, cancel,
      mul_one] at e
  exact (eq_sub_of_add_eq' e.symm)
#print axioms sumQuotient_of_fraction
end Leb
