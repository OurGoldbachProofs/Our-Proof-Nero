import Q484.Readout.RoundComplex
import Q484.Readout.GaussianDigit
import Q484.Readout.RadixAssembly
import Q484.Smooth.DigitWord

namespace Q484.Criterion

open Polynomial Q484.Readout

private theorem networkDigitWord (r : ℕ) (a : ℤ) (ha : |a| ≤ 2^(2*r)) :
    ∃ u : Fin (2*r+1) → ℤ, (∀ i, (u i).natAbs < 2) ∧
      (digitPoly r u).eval 2 = (a : ℂ) := by
  have h : a.natAbs ≤ 2^(2*r) := by
    rw [← Int.natCast_natAbs] at ha
    exact_mod_cast ha
  have hlt : a.natAbs < 2^(2*r+1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ)^(2*r) := by positivity
    omega
  obtain ⟨u, hu, he⟩ := Q484.Smooth.signedDigits (m := 2) (by decide) a hlt
  refine ⟨u, hu, ?_⟩
  have hc := congrArg (fun z : ℤ => (z : ℂ)) he
  simp only [digitPoly, shiftedPoly, Polynomial.eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X]
  simpa using hc.symm

private theorem networkDigitCoeff (r : ℕ) (u : Fin (2*r+1) → ℤ)
    (hu : ∀ i, (u i).natAbs < 2) (n : ℕ) : ‖(digitPoly r u).coeff n‖ ≤ 1 := by
  by_cases hn : n < 2*r+1
  · let j : Fin (2*r+1) := ⟨n, hn⟩
    rw [digitPoly, shiftedPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · have hj : |u j| ≤ 1 := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Nat.le_of_lt_succ (hu j) : (u j).natAbs ≤ 1)
      simp only [coeff_C_mul_X_pow, j, ite_true]
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast hj
    · intro i _ hij
      have h : i.val ≠ n := fun he => hij (Fin.ext he)
      simp [coeff_C_mul_X_pow, h, Ne.symm h]
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt ((digitPoly_natDegree_le r u).trans_lt (by omega))]
    simp

theorem networkDigits {σ : Type} (r : ℕ) (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ 2^r) :
    ∃ u v : σ → Fin (2*r+1) → ℤ,
      (∀ i j, (u i j).natAbs < 2 ∧ (v i j).natAbs < 2) ∧
      (∀ i, ‖x i - radixEval r (fun j => gaussianDigit r (u j) (v j)) 2
        (MvPolynomial.X i)‖ ≤ 2 / (2 : ℝ)^r) ∧
      ∀ i n, ‖(gaussianDigit r (u i) (v i)).coeff n‖ ≤ 2 := by
  classical
  choose a b hab using fun i => roundComplex (x i) r
  choose u hu using fun i => networkDigitWord r (a i) ((hab i).2 (hx i)).1
  choose v hv using fun i => networkDigitWord r (b i) ((hab i).2 (hx i)).2
  refine ⟨u, v, fun i j => ⟨(hu i).1 j, (hv i).1 j⟩, ?_, ?_⟩
  · intro i
    rw [radixEval, MvPolynomial.eval₂Hom_X']
    simp only [gaussianDigit, eval_add, eval_mul, eval_C, (hu i).2, (hv i).2,
      mul_comm Complex.I]
    exact (hab i).1
  · intro i n
    rw [gaussianDigit, coeff_add, coeff_C_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith [networkDigitCoeff r (u i) (hu i).1 n, networkDigitCoeff r (v i) (hv i).1 n]

end Q484.Criterion
