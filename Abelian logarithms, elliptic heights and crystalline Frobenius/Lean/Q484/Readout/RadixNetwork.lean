import Q484.Readout.RadixAssembly
import Q484.Readout.NetworkDegree
import Q484.Readout.NetworkInteger
import Q484.Readout.Radix

namespace Q484.Readout
open Polynomial
noncomputable section

variable {σ J L P : Type} [Fintype L] [Fintype P] {s : ℕ}

def chainEntry (e₁ e₂ : L → J → P → MvPolynomial σ ℤ)
    (b₁ b₂ : L → J → P → Fin s → MvPolynomial σ ℤ)
    (l : L) (j : J) : MvPolynomial σ ℤ :=
  ∑ p, e₁ l j p * e₂ l j p * ∏ i, b₁ l j p i * b₂ l j p i

theorem chainPower_degree (t : ℕ) (a : L → MvPolynomial σ ℤ)
    (e₁ e₂ : L → J → P → MvPolynomial σ ℤ)
    (b₁ b₂ : L → J → P → Fin s → MvPolynomial σ ℤ)
    (ha : ∀ l, (a l).totalDegree ≤ 1)
    (he₁ : ∀ l j p, (e₁ l j p).totalDegree ≤ 1)
    (he₂ : ∀ l j p, (e₂ l j p).totalDegree ≤ 1)
    (hb₁ : ∀ l j p i, (b₁ l j p i).totalDegree ≤ 1)
    (hb₂ : ∀ l j p i, (b₂ l j p i).totalDegree ≤ 1)
    (x : Fin t → J) :
    (networkPower t a (chainEntry e₁ e₂ b₁ b₂) x).totalDegree ≤ 1 + t * (2 + 2 * s) :=
  networkPolynomial_degree a (fun l j => e₁ l (x j)) (fun l j => e₂ l (x j))
    (fun l j => b₁ l (x j)) (fun l j => b₂ l (x j)) ha
    (fun l j => he₁ l (x j)) (fun l j => he₂ l (x j))
    (fun l j => hb₁ l (x j)) (fun l j => hb₂ l (x j))

theorem radix_integral (d r m : ℕ) (u : σ → Fin (2*r+1) → ℤ)
    (hm : m ≤ r*d) (p : MvPolynomial σ ℤ) :
    ∃ n : ℤ, (2 : ℂ)^m * truncateAt (r*d) m
      (shiftedNetwork p d r (fun i => digitPoly r (u i))) = (n : ℂ) :=
  truncateAt_integral _ _ _ hm
    (shiftedNetwork_integer p d r _ (fun i => digitPoly_integer r (u i)))

def radixNode {n : ℕ} (i : Fin n) : ℂ := ((i.val + 1 : ℕ) : ℂ)

theorem radixNode_injective (n : ℕ) : Function.Injective (@radixNode n) := by
  intro i j h
  unfold radixNode at h
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective h))

theorem radixNode_ne {n : ℕ} (i : Fin n) : radixNode i ≠ 0 := by
  unfold radixNode
  exact_mod_cast Nat.succ_ne_zero i.val

theorem radix_sum (t d r m : ℕ) (digit : σ → ℂ[X])
    (hdigit : ∀ i, (digit i).natDegree ≤ 2*r)
    (a : L → MvPolynomial σ ℤ) (T : L → J → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d) :
    (fun x => truncateAt (r*d) m (shiftedNetwork (networkPower t a T x) d r digit)) =
      ∑ k : Fin (2*r*d+1) × L,
        (truncateAt (r*d) m (Lagrange.basis Finset.univ radixNode k.1) * radixNode k.1 ^ (r*d) *
          radixEval r digit (radixNode k.1) (a k.2)) •
          (fun x => ∏ j, radixEval r digit (radixNode k.1) (T k.2 (x j))) := by
  simpa only [eval_C] using radix_decomposition t d r m digit hdigit a T h
    radixNode (radixNode_injective _) radixNode_ne
    (fun k x => C (∏ j, radixEval r digit (radixNode k.1) (T k.2 (x j))))
    (fun _ _ _ => eval_C)

end
end Q484.Readout
