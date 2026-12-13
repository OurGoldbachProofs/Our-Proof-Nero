import Mathlib
open Real MeasureTheory
namespace Leb

theorem wave_polynomial {N : ℕ} (f R : ℝ → ℝ) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ 2*N)
    (he : ∀ s : ℝ, P.eval (Complex.exp (s * Complex.I)) =
      Complex.exp ((N : ℂ)*s*Complex.I) * f s)
    (hR : IntervalIntegrable R volume (-π) π)
    (hzero : ∀ m : ℤ, |m| < 3*(N:ℤ) →
      (∫ s in -π..π, (R s:ℂ)*Complex.exp (Complex.I*m*s)) = 0)
    (k : ℤ) (hk : |k| < 2*(N:ℤ)) :
    (∫ s in -π..π, ((R s*f s:ℝ):ℂ)*Complex.exp (Complex.I*k*s)) = 0 := by
  have hc : IntervalIntegrable (fun s => (R s:ℂ)) volume (-π) π :=
    ⟨hR.1.ofReal, hR.2.ofReal⟩
  let term (i : ℕ) (s : ℝ) := P.coeff i *
    ((R s : ℂ) * Complex.exp (Complex.I * ((k + i - N : ℤ) : ℂ) * s))
  have hi (i : ℕ) : IntervalIntegrable (term i) volume (-π) π := by
    unfold term
    exact (hc.mul_continuousOn (g := fun s : ℝ =>
      Complex.exp (Complex.I * ((k + i - N : ℤ) : ℂ) * s)) (by fun_prop)).const_mul _
  have expand (s : ℝ) : ((R s*f s:ℝ):ℂ)*Complex.exp (Complex.I*k*s) =
      ∑ i ∈ Finset.range (P.natDegree+1), term i s := by
    trans (R s:ℂ) * P.eval (Complex.exp (s * Complex.I)) *
      Complex.exp (Complex.I*((k:ℂ)-N)*s)
    · rw [he, Complex.ofReal_mul,
        show Complex.I*(k:ℂ)*s =
          (N:ℂ)*s*Complex.I + Complex.I*((k:ℂ)-N)*s by ring, Complex.exp_add]
      ring
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold term
    push_cast
    rw [← Complex.exp_nat_mul,
      show Complex.I*((k:ℂ)+i-N)*s =
        (i:ℂ)*(s*Complex.I) + Complex.I*((k:ℂ)-N)*s by ring, Complex.exp_add]
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (f := term) (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i h
  have hlt := Finset.mem_range.mp h
  have bound : |(k+i-N : ℤ)| < 3*(N:ℤ) := by
    rw [abs_lt] at hk ⊢
    omega
  unfold term
  rw [intervalIntegral.integral_const_mul, hzero _ bound, mul_zero]

#print axioms wave_polynomial
end Leb
