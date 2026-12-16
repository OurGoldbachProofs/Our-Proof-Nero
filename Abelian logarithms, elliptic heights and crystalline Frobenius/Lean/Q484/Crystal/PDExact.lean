import Q484.Crystal.PDTaylor
import Q484.Crystal.PDPrimitive

namespace Q484.Crystal
open Polynomial
variable {R : Type*} [CommRing R] {I : Ideal R}

noncomputable def pdExpansion (x : R) (P : R[X]) : ℕ →₀ R := by
  classical
  exact {
    toFun := fun n => (taylor x P).coeff n * (n.factorial : R)
    support := (taylor x P).support.filter fun n =>
      (taylor x P).coeff n * (n.factorial : R) ≠ 0
    mem_support_toFun := by
      intro n
      rw [Finset.mem_filter, Polynomial.mem_support_iff]
      exact ⟨And.right, fun h => ⟨left_ne_zero_of_mul h, h⟩⟩ }

theorem pdExpansion_apply (x : R) (P : R[X]) (n : ℕ) :
    pdExpansion x P n = (taylor x P).coeff n * (n.factorial : R) := rfl

theorem pdExpansion_derivative (x : R) (P : R[X]) :
    pdExpansion x (derivative P) = pdDiff (pdExpansion x P) := by
  have ht : taylor x (derivative P) = derivative (taylor x P) := by
    change (derivative P).comp (X + C x) = derivative (P.comp (X + C x))
    rw [derivative_comp]
    simp
  ext n
  rw [pdDiff_apply, pdExpansion_apply, pdExpansion_apply, ht, coeff_derivative,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

noncomputable def pdIntegral (x : R) (P : R[X]) : ℕ →₀ R :=
  pdPrimitive (pdExpansion x P)

theorem pdIntegral_spec (x : R) (P : R[X]) :
    pdDiff (pdIntegral x P) = pdExpansion x P ∧ pdIntegral x P 0 = 0 :=
  ⟨pdDiff_primitive _, rfl⟩

noncomputable def pdEvaluate (h : DividedPowers I) (δ : R) : (ℕ →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun n => h.dpow n δ)

theorem pdEvaluate_expansion (h : DividedPowers I) {δ : R} (hd : δ ∈ I)
    (x : R) (P : R[X]) :
    pdEvaluate h δ (pdExpansion x P) = P.eval (x + δ) := by
  have ev : P.eval (x + δ) = (taylor x P).eval δ := by
    change P.eval (x + δ) = (P.comp (X + C x)).eval δ
    rw [eval_comp, eval_add, eval_X, eval_C, add_comm]
  rw [ev, eval_eq_sum_range, pdEvaluate, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [smul_eq_mul, pdExpansion_apply, mul_assoc, ← pd_power h hd]
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [Finsupp.mem_support_iff, pdExpansion_apply] at hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_natDegree_of_ne_zero (left_ne_zero_of_mul hn)))
  · intro n _ hn
    rw [Finsupp.notMem_support_iff, pdExpansion_apply] at hn
    rw [pd_power h hd n, ← mul_assoc, hn, zero_mul]

theorem pd_exact (h : DividedPowers I) {δ : R} (hd : δ ∈ I) (x : R) (g : R[X]) :
    pdEvaluate h δ (pdIntegral x (derivative g)) = g.eval (x + δ) - g.eval x := by
  have h0 : pdExpansion x g 0 = g.eval x := by
    rw [pdExpansion_apply]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
    change (g.comp (X + C x)).coeff 0 = _
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  rw [pdIntegral, pdExpansion_derivative, pdPrimitive_diff, map_sub,
    pdEvaluate_expansion h hd, h0]
  simp [pdEvaluate, h.dpow_zero hd]

end Q484.Crystal
