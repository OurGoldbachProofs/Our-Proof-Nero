import Q484.Readout.RadixNetwork
import Q484.Readout.GaussianDigit
import Q484.Readout.GaussianNetwork
import Q484.Readout.PairIntegral
import Q484.Readout.ConjEval

namespace Q484.Readout
open Polynomial
noncomputable section

variable {σ L J : Type} [Fintype L]

def pairedTruncation (d r m : ℕ) (digit : σ → ℂ[X]) (p : MvPolynomial σ ℤ) : ℂ :=
  truncateAt (r*d) m (shiftedNetwork p d r digit +
    (shiftedNetwork p d r digit).map (starRingEnd ℂ))

theorem pairedTruncation_integral (d r m : ℕ) (u v : σ → Fin (2*r+1) → ℤ)
    (hm : m ≤ r*d) (p : MvPolynomial σ ℤ) :
    ∃ n : ℤ, (2 : ℂ)^m * pairedTruncation d r m
      (fun i => gaussianDigit r (u i) (v i)) p = (n : ℂ) :=
  truncateAt_integral _ _ _ hm
    (pairIntegral _ (shiftedNetwork_gaussian p d r _ (fun i => gaussianDigit_integer r (u i) (v i))))

theorem pairedTruncation_sum (t d r m : ℕ) (digit : σ → ℂ[X])
    (hdigit : ∀ i, (digit i).natDegree ≤ 2*r)
    (a : L → MvPolynomial σ ℤ) (T : L → J → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d) (x : Fin t → J) :
    pairedTruncation d r m digit (networkPower t a T x) =
      ∑ k : Fin (2*r*d+1) × L,
        let c := truncateAt (r*d) m (Lagrange.basis Finset.univ radixNode k.1) *
          radixNode k.1 ^ (r*d) * radixEval r digit (radixNode k.1) (a k.2)
        c * (∏ j, radixEval r digit (radixNode k.1) (T k.2 (x j))) +
          star c * ∏ j, star (radixEval r digit (radixNode k.1) (T k.2 (x j))) := by
  have he := congrFun (radix_sum t d r m digit hdigit a T h) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [pairedTruncation, map_add, truncateAt_map_conj, he]
  simp only [star_sum, star_mul, star_prod, ← Finset.sum_add_distrib, mul_comm]

end
end Q484.Readout
