import Q484.Crystal.Separation

namespace Q484.Crystal

open MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι]

def tensorOp (k : ℕ) (M : Matrix ι ι ℂ) (x : (Fin k → ι) → ℂ) :
    (Fin k → ι) → ℂ :=
  fun i => ∑ j : Fin k → ι, (∏ t, M (i t) (j t)) * x j

private theorem tensorFunctional {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℂ) →ₗ[ℂ] ℂ) (v : I → ℂ) :
    (∑ i, v i * f (Pi.single i 1)) = f v := by
  have e : (∑ i, v i • (Pi.single i 1 : I → ℂ)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f e

/-- Each tensor entry has k factors. Taking a linear functional introduces
only constant coefficients, also for the zeroth tensor power. -/
theorem tensor_action_degree (k : ℕ) (A : (Fin 5 → ℂ) → Matrix ι ι ℂ)
    (ha : ∀ i j, ∃ p : MvPolynomial (Fin 5) ℂ,
      p.totalDegree ≤ 5 ∧ ∀ z, eval z p = A z i j)
    (x : (Fin k → ι) → ℂ) (f : ((Fin k → ι) → ℂ) →ₗ[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin 5) ℂ, p.totalDegree ≤ 5 * k ∧
      ∀ z, eval z p = f (tensorOp k (A z) x) := by
  classical
  choose p hp he using ha
  refine ⟨∑ i : Fin k → ι, (∑ j : Fin k → ι,
    (∏ t, p (i t) (j t)) * C (x j)) * C (f (Pi.single i 1)), ?_, ?_⟩
  · apply (totalDegree_finsetSum _ _).trans
    refine Finset.sup_le fun i _ => ?_
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, add_zero]
    apply (totalDegree_finsetSum _ _).trans
    refine Finset.sup_le fun j _ => ?_
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, add_zero]
    apply (totalDegree_finsetProd _ _).trans
    simpa [Nat.mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hp (i t) (j t)))
  · intro z
    simp only [map_sum, map_mul, map_prod, eval_C, he]
    exact tensorFunctional f (tensorOp k (A z) x)

theorem finite_tensor_tests (ι : Type*) [Fintype ι] (k : ℕ) :
    ∃ s : Finset (Fin 5 → ℤ), ∀ (W : Submodule ℂ ((Fin k → ι) → ℂ))
      (A : Matrix (Fin 2) (Fin 2) ℂ → Matrix ι ι ℂ),
      (∀ i j, ∃ p : MvPolynomial (Fin 5) ℂ, p.totalDegree ≤ 5 ∧
        ∀ z, eval z p = A (fiveShears z) i j) →
      (∀ b ∈ s, ∀ x ∈ W, tensorOp k (A (fiveShears (fun i => (b i : ℂ)))) x ∈ W) →
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → ∀ x ∈ W, tensorOp k (A M) x ∈ W := by
  obtain ⟨s, hs⟩ := finite_action_tests (E := (Fin k → ι) → ℂ) (5 * k)
  exact ⟨s, fun W A ha => hs W (fun M => tensorOp k (A M))
    (tensor_action_degree k (fun z => A (fiveShears z)) ha)⟩

end
end Q484.Crystal
