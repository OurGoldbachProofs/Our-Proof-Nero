import Mathlib

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F] {base c : ℕ} {P Q : PowerSeries F}

def CMFactorial (base c : ℕ) (P : PowerSeries F) : Prop :=
  ∀ n, IsIntegral ℤ (((base : F)^n * ((c*n).factorial : F)) * coeff n P)

theorem cm_factorial_mul_term {i j : ℕ} {x y : F}
    (hx : IsIntegral ℤ (((base:F)^i * ((c*i).factorial : F)) * x))
    (hy : IsIntegral ℤ (((base:F)^j * ((c*j).factorial : F)) * y)) :
    IsIntegral ℤ (((base:F)^(i+j) * ((c*(i+j)).factorial : F)) * (x*y)) := by
  obtain ⟨m, hm⟩ := Nat.factorial_mul_factorial_dvd_factorial_add (c*i) (c*j)
  rw [Nat.mul_add, hm, Nat.cast_mul, Nat.cast_mul, pow_add]
  have hm' : IsIntegral ℤ (m : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F (m : ℤ)))
  convert (hx.mul hy).mul hm' using 1
  ring

theorem CMFactorial.mul (h : CMFactorial base c P) (g : CMFactorial base c Q) :
    CMFactorial base c (P*Q) := by
  intro n
  rw [coeff_mul, Finset.mul_sum]
  apply (integralClosure ℤ F).sum_mem
  intro ij hij
  have hs : ij.1 + ij.2 = n := by simpa using hij
  subst n
  exact cm_factorial_mul_term (h ij.1) (g ij.2)

theorem CMFactorial.one : CMFactorial base c (1 : PowerSeries F) := by
  intro n
  by_cases hn : n = 0
  · subst n
    simpa using (isIntegral_one : IsIntegral ℤ (1 : F))
  · simpa [coeff_one, hn] using (isIntegral_zero : IsIntegral ℤ (0 : F))

theorem CMFactorial.pow (h : CMFactorial base c P) (n : ℕ) :
    CMFactorial base c (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact CMFactorial.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem CMFactorial.neg (h : CMFactorial base c P) : CMFactorial base c (-P) := by
  intro n
  rw [map_neg, mul_neg]
  exact (h n).neg

theorem CMFactorial.add (h : CMFactorial base c P) (g : CMFactorial base c Q) :
    CMFactorial base c (P+Q) := by
  intro n
  rw [map_add, mul_add]
  exact (h n).add (g n)

theorem CMFactorial.sub (h : CMFactorial base c P) (g : CMFactorial base c Q) :
    CMFactorial base c (P-Q) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

end Q484.Signed
