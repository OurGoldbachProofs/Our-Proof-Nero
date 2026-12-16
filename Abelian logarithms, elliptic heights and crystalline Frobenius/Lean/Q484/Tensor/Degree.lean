import Q484.Tensor.Samples

namespace Q484.Tensor
open MvPolynomial

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

/-- Lines 795–809. The degree bound may be shared by all array entries. -/
theorem sampleIntegerGrid (p : MvPolynomial I K) (d : ℕ) (hp : p.totalDegree ≤ d)
    (x : I → K) :
    eval x p = ∑ j : I → Fin (d + 1), eval (fun i => ((j i).val : K)) p *
      ∏ i, (Lagrange.basis Finset.univ (fun k : Fin (d + 1) => (k.val : K))
        (j i)).eval (x i) := by
  have hnode : Function.Injective (fun k : Fin (d + 1) => (k.val : K)) := by
    intro a b h
    exact Fin.ext (Nat.cast_injective (R := K) h)
  have hdeg : ∀ m ∈ p.support, ∀ i : I, m i < Fintype.card (Fin (d + 1)) := by
    intro m hm i
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans
      ((degreeOf_le_totalDegree p i).trans hp))
  simp only [MvPolynomial.eval_eq']
  exact samplePolynomial _ hnode x p.support _ (fun m i => m i) hdeg

/-- Finite path summation costs no additional degree. -/
theorem samplePathDegree {P S : Type*} (paths : Finset P) (steps : P → Finset S)
    (factor : P → S → MvPolynomial I K) {lengthBound d : ℕ}
    (hlen : ∀ a ∈ paths, (steps a).card ≤ lengthBound)
    (hdeg : ∀ a ∈ paths, ∀ b ∈ steps a, (factor a b).totalDegree ≤ d) :
    (∑ a ∈ paths, ∏ b ∈ steps a, factor a b).totalDegree ≤ lengthBound * d := by
  refine (totalDegree_finsetSum paths (fun a => ∏ b ∈ steps a, factor a b)).trans ?_
  refine Finset.sup_le fun a ha => ?_
  refine (totalDegree_finsetProd (steps a) (factor a)).trans ?_
  refine (Finset.sum_le_sum (s := steps a) (hdeg a ha)).trans ?_
  simpa using Nat.mul_le_mul_right d (hlen a ha)

theorem sampleTensorDegree {t d : ℕ} (p : Fin t → MvPolynomial I K)
    (hp : ∀ r, (p r).totalDegree ≤ d) :
    (∏ r, p r).totalDegree ≤ t * d := by
  apply (totalDegree_finsetProd Finset.univ p).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hp r))

/-- Tensor entries are products of possibly different entries. Interpolation
uses one common grid and the weights are independent of those entries. -/
theorem sampleTensorGrid {t d : ℕ} (p : Fin t → MvPolynomial I K)
    (hp : ∀ r, (p r).totalDegree ≤ d) (x : I → K) :
    (∏ r, eval x (p r)) =
      ∑ j : I → Fin (t * d + 1), (∏ r, eval (fun i => ((j i).val : K)) (p r)) *
        ∏ i, (Lagrange.basis Finset.univ (fun k : Fin (t * d + 1) => (k.val : K))
          (j i)).eval (x i) := by
  simpa only [map_prod] using sampleIntegerGrid _ _ (sampleTensorDegree p hp) x

theorem sampleGridCard (d : ℕ) : Fintype.card (I → Fin (d + 1)) =
    (d + 1) ^ Fintype.card I := by
  rw [Fintype.card_fun, Fintype.card_fin]

end Q484.Tensor
