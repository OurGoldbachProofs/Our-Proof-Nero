import GapsSievePairEnvelope
import GapsSievePairDiag
import GapsSievePairPoly
import GapsSievePairErr
open Finset Filter
namespace Gaps.Sieve
variable {K W N m : ℕ} {i j : Fin K}

theorem pair_fold (hne : i ≠ j) (hN : 1 < N)
    (hv : VarEstimates K N W) (hm : Real.log K ≤ 193*m)
    (hb : varB W N / 5 ≤ mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊) :
    ∃ f : (Fin K → ℕ) → ℝ, (∀ d ∈ box K W N, |f d| ≤ 1) ∧
      (∀ d ∈ box K W N, f d ≠ 0 → (∏ k, (d k:ℝ)) ≤ (N:ℝ)^(9/20:ℝ)) ∧
      diag W N f ≤ 218*((m:ℝ)/K)^2 * varD W N K ^ K ∧
      ∀ (H : Fin K → ℕ) n, N < n → (n+H i).Prime → (n+H j).Prime →
        poly W N H f n = poly W N H (y N) n := by
  have pos : 0 < mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊ := lt_of_lt_of_le (div_pos hv.posB (by norm_num)) hb
  exact ⟨pairCoeff W N i j, fun d hd =>
    (pair_coeff_envelope hne hN hd).trans (pairEnvelope_le_one W N i j d),
    fun _ hd => pair_coeff_support hne hN hd,
    pair_diag_of_le hne hv hm hb (fun _ hd => pair_coeff_envelope hne hN hd),
    pair_poly hne hN pos⟩
#print axioms pair_fold
end Gaps.Sieve
