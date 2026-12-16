import Q484.Readout.HomogenizeRadix
import Q484.Readout.Truncate
import Q484.Criterion.ModelDecomposition

namespace Q484.Readout
open Polynomial
noncomputable section

variable {σ J L : Type} [Fintype L]

def networkPower (t : ℕ) (a : L → MvPolynomial σ ℤ)
    (T : L → J → MvPolynomial σ ℤ) (x : Fin t → J) : MvPolynomial σ ℤ :=
  ∑ l, a l * ∏ j, T l (x j)

def radixEval (r : ℕ) (digit : σ → ℂ[X]) (z : ℂ) : MvPolynomial σ ℤ →+* ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => (digit i).eval z / z^r)

theorem shiftedNetwork_power (t d r : ℕ) (digit : σ → ℂ[X])
    (a : L → MvPolynomial σ ℤ) (T : L → J → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d) (z : ℂ) (hz : z ≠ 0)
    (x : Fin t → J) :
    (shiftedNetwork (networkPower t a T x) d r digit).eval z =
      z^(r*d) * ∑ l, radixEval r digit z (a l) * ∏ j, radixEval r digit z (T l (x j)) := by
  rw [shiftedNetwork_eval _ _ _ _ (h x) hz]
  change z^(r*d) * radixEval r digit z (networkPower t a T x) = _
  simp only [networkPower, map_sum, map_mul, map_prod]

theorem radix_decomposition (t d r m : ℕ) (digit : σ → ℂ[X])
    (hdigit : ∀ i, (digit i).natDegree ≤ 2*r)
    (a : L → MvPolynomial σ ℤ) (T : L → J → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d)
    (v : Fin (2*r*d+1) → ℂ) (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (p : Fin (2*r*d+1) × L → (Fin t → J) → ℂ[X])
    (hz : ∀ i l x, (p (i,l) x).eval 0 = ∏ j, radixEval r digit (v i) (T l (x j))) :
    (fun x => truncateAt (r*d) m (shiftedNetwork (networkPower t a T x) d r digit)) =
      ∑ k : Fin (2*r*d+1) × L,
        (truncateAt (r*d) m (Lagrange.basis Finset.univ v k.1) * v k.1 ^ (r*d) *
          radixEval r digit (v k.1) (a k.2)) • (fun x => (p k x).eval 0) := by
  exact Q484.Criterion.modelDecomposition v hv hn (truncateAt (r*d) m) (r*d) t
    (fun x => shiftedNetwork (networkPower t a T x) d r digit)
    (fun x => shiftedNetwork_degree _ d r digit (h x) hdigit)
    (fun z l => radixEval r digit z (a l)) (fun z l j => radixEval r digit z (T l j))
    p (shiftedNetwork_power t d r digit a T h) hz

end
end Q484.Readout
