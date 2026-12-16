import Q484.Criterion.PairedMass
import Q484.Criterion.OriginalApprox
import Q484.Readout.PairedNetwork
import Q484.Readout.RadixTail

namespace Q484.Criterion
open Q484.Readout Q484.Spectral Polynomial

/-- The final rounding error of the paired network follows from an unpaired
coefficient mass and the error in evaluating the digits at two. -/
theorem pairedTail {σ J : Type} [Fintype J] (d r m : ℕ)
    (digit : σ → ℂ[X]) (f : J → MvPolynomial σ ℤ) (hd : ∀ j, (f j).totalDegree ≤ d)
    (Y : EuclideanSpace ℂ J) (ε M : ℝ) (hM : 0 ≤ M)
    (happrox : ‖Y - traceVector (fun j => ((radixEval r digit 2 (f j)) +
      star (radixEval r digit 2 (f j))).re)‖ ≤ ε)
    (hmass : ∀ j, let P := shiftedNetwork (f j) d r digit
      (∑ i ∈ P.support, ‖P.coeff i‖) ≤ M) :
    ‖Y - traceVector (fun j => (pairedTruncation d r m digit (f j)).re)‖ ≤
      ε + Real.sqrt (Fintype.card J) * (2 * M / (2 : ℝ)^m) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add happrox ?_)
  rw [norm_sub_rev]
  apply corrected_frob_bound _ _ (by positivity)
  intro j
  let P := shiftedNetwork (f j) d r digit
  let z := radixEval r digit 2 (f j)
  have he : P.eval 2 = 2^(r*d) * z :=
    shiftedNetwork_eval (f j) d r digit (hd j) (by norm_num : (2 : ℂ) ≠ 0)
  have eq : (P + P.map (starRingEnd ℂ)).eval 2 / 2^(r*d) = z + star z := by
    rw [eval_add, eval_map_conj, star_ofNat, he, star_mul, star_pow, star_ofNat,
      mul_comm (star z), ← mul_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  have ht := truncateAt_tail (r*d) m (P + P.map (starRingEnd ℂ))
  rw [eq] at ht
  change ‖((pairedTruncation d r m digit (f j)).re : ℂ) - ((z + star z).re : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (ht.trans ?_)
  exact div_le_div_of_nonneg_right ((pairedMass P _).trans
    (mul_le_mul_of_nonneg_left (hmass j) (by norm_num))) (by positivity)

end Q484.Criterion
