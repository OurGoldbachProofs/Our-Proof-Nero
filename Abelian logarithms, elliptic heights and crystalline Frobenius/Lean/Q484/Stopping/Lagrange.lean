import Mathlib

namespace Q484.Stopping
open Polynomial

variable {ι : Type*}

/- L1236. The index set omits the distinguished node. -/
noncomputable def lagrangeRow (s : Finset ι) (node : ι → ℂ) (x : ℂ) : ℂ[X] :=
  C (∏ i ∈ s, (x - node i)⁻¹) * ∏ i ∈ s, (X - C (node i))

theorem lagrangeRow_self (s : Finset ι) (node : ι → ℂ) (x : ℂ)
    (hx : ∀ i ∈ s, x ≠ node i) :
    (lagrangeRow s node x).eval x = 1 := by
  have h : ∏ i ∈ s, (x - node i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hx i hi)
  simp only [lagrangeRow, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    Finset.prod_inv_distrib]
  exact inv_mul_cancel₀ h

theorem lagrangeRow_other (s : Finset ι) (node : ι → ℂ) (x : ℂ)
    {i : ι} (hi : i ∈ s) :
    (lagrangeRow s node x).eval (node i) = 0 := by
  simp only [lagrangeRow, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hi (sub_self _))

theorem nodeProductCoeffBound (s : Finset ι) (node : ι → ℂ) (R : ℝ)
    (hr : 0 ≤ R) (hn : ∀ i ∈ s, ‖node i‖ ≤ R) (n : ℕ) :
    ‖(∏ i ∈ s, (X - C (node i))).coeff n‖ ≤ (1 + R)^s.card := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    have h := ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
    have hR := hn i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ,
      mul_comm (X - C (node i)), mul_sub, coeff_sub, coeff_mul_C, mul_add, mul_one]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · cases n with
      | zero => simp only [coeff_mul_X_zero, norm_zero]; positivity
      | succ n => rw [coeff_mul_X]; exact h n
    · rw [norm_mul]
      exact mul_le_mul (h n) hR (norm_nonneg _) (by positivity)

theorem lagrangeCoeffBound (s : Finset ι) (node : ι → ℂ) (x : ℂ) (R K : ℝ)
    (hr : 0 ≤ R) (hn : ∀ i ∈ s, ‖node i‖ ≤ R)
    (hd : ∏ i ∈ s, ‖x - node i‖⁻¹ ≤ K) (n : ℕ) :
    ‖(lagrangeRow s node x).coeff n‖ ≤ K * (1 + R)^s.card := by
  rw [lagrangeRow, coeff_C_mul, norm_mul]
  refine mul_le_mul ?_ (nodeProductCoeffBound s node R hr hn n) (norm_nonneg _) ?_
  · simpa only [norm_prod, norm_inv] using hd
  · exact le_trans (by positivity) hd

theorem lagrangeRecover [DecidableEq ι] (s : Finset ι) (node data : ι → ℂ)
    (hinj : Set.InjOn node (↑s : Set ι)) {j : ι} (hj : j ∈ s) :
    (∑ i ∈ s, C (data i) * lagrangeRow (s.erase i) node (node i)).eval (node j) =
      data j := by
  change (evalRingHom (node j)) (∑ i ∈ s, C (data i) *
    lagrangeRow (s.erase i) node (node i)) = data j
  rw [map_sum, Finset.sum_eq_single_of_mem j hj]
  · change (C (data j) * lagrangeRow (s.erase j) node (node j)).eval (node j) = data j
    rw [eval_mul, eval_C, lagrangeRow_self, mul_one]
    intro i hi heq
    obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
    exact hne (hinj his hj heq.symm)
  · intro i _ hne
    change (C (data i) * lagrangeRow (s.erase i) node (node i)).eval (node j) = 0
    rw [eval_mul, lagrangeRow_other _ _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩),
      mul_zero]

end Q484.Stopping
