import Q484.Tensor.Degree

namespace Q484.Tensor
open MvPolynomial

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem sampleCartesianMonomial (v : I → J → K) (hv : ∀ i, Function.Injective (v i))
    (x : I → K) (n : I → ℕ) (hn : ∀ i, n i < Fintype.card J) :
    (∏ i, x i ^ n i) = ∑ j : I → J, (∏ i, v i (j i) ^ n i) *
      ∏ i, (Lagrange.basis Finset.univ (v i) (j i)).eval (x i) := by
  calc
    _ = ∏ i, ∑ j, v i j ^ n i * (Lagrange.basis Finset.univ (v i) j).eval (x i) :=
      Finset.prod_congr rfl fun i _ => samplePower (v i) (hv i) (x i) (n i) (hn i)
    _ = _ := by
      rw [Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]

theorem sampleCartesianPolynomial (p : MvPolynomial I K) (hp : p.totalDegree < Fintype.card J)
    (x : I → K) (v : I → J → K) (hv : ∀ i, Function.Injective (v i)) :
    eval x p = ∑ j : I → J, eval (fun i => v i (j i)) p *
      ∏ i, (Lagrange.basis Finset.univ (v i) (j i)).eval (x i) := by
  simp only [MvPolynomial.eval_eq', Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hn : ∀ i : I, m i < Fintype.card J := fun i =>
    lt_of_le_of_lt ((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree p i)) hp
  rw [sampleCartesianMonomial v hv x (fun i => m i) hn, Finset.mul_sum]
  simp only [mul_assoc]

/-- Lines 795–809. Coordinate grids may differ even when their sizes coincide. -/
theorem sampleCartesianGrid {t d : ℕ} (p : Fin t → MvPolynomial I K)
    (hp : ∀ r, (p r).totalDegree ≤ d) (x : I → K)
    (v : I → Fin (t * d + 1) → K) (hv : ∀ i, Function.Injective (v i)) :
    (∏ r, eval x (p r)) =
      ∑ j : I → Fin (t * d + 1), (∏ r, eval (fun i => v i (j i)) (p r)) *
        ∏ i, (Lagrange.basis Finset.univ (v i) (j i)).eval (x i) := by
  have hd : (∏ r, p r).totalDegree < Fintype.card (Fin (t * d + 1)) := by
    rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    apply (totalDegree_finsetProd Finset.univ p).trans
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hp r))
  simpa only [map_prod] using sampleCartesianPolynomial _ hd x v hv

end Q484.Tensor
