import Q484.Crystal.TensorAction

namespace Q484.Crystal

noncomputable section

variable {ι : Type*}

def tensorPower (k : ℕ) (x : ι → ℂ) : (Fin k → ι) → ℂ :=
  fun i => ∏ t, x (i t)

variable [Fintype ι]

theorem tensorOp_power (k : ℕ) (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    tensorOp k M (tensorPower k x) = tensorPower k (M.mulVec x) := by
  classical
  funext i
  simp only [tensorOp, tensorPower, Matrix.mulVec, dotProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => M (i t) j * x j)).symm

def tensorCLM (k : ℕ) (M : Matrix ι ι ℂ) :
    ((Fin k → ι) → ℂ) →L[ℂ] ((Fin k → ι) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := tensorOp k M
      map_add' := by
        intro x y
        funext i
        simp [tensorOp, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext i
        simp [tensorOp, Finset.mul_sum, mul_left_comm] }

@[simp] theorem tensorCLM_apply (k : ℕ) (M : Matrix ι ι ℂ) (x : (Fin k → ι) → ℂ) :
    tensorCLM k M x = tensorOp k M x := rfl

theorem tensorCLM_norm (k : ℕ) (M : Matrix ι ι ℂ) (R : ℝ) (hr : 0 ≤ R)
    (h : ∀ i, ∑ j, ‖M i j‖ ≤ R) : ‖tensorCLM k M‖ ≤ R ^ k := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hr k)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R ^ k * ‖x‖)).2
  intro i
  rw [tensorCLM_apply]
  unfold tensorOp
  calc
    _ ≤ ∑ j : Fin k → ι, ‖(∏ t, M (i t) (j t)) * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin k → ι, (∏ t, ‖M (i t) (j t)‖) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (by positivity)
    _ = (∏ t, ∑ j, ‖M (i t) j‖) * ‖x‖ := by
      rw [← Finset.sum_mul, Fintype.prod_sum (fun t j => ‖M (i t) j‖)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have he (s : Finset (Fin k)) : (∏ t ∈ s, ∑ j, ‖M (i t) j‖) ≤ R ^ s.card := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert t s ht ih =>
          rw [Finset.prod_insert ht, Finset.card_insert_of_notMem ht, pow_succ']
          exact mul_le_mul (h (i t)) ih (by positivity) hr
      simpa using he Finset.univ

end
end Q484.Crystal
