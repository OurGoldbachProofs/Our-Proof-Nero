import Mathlib

namespace Q484.Crystal

variable {K : Type*} [NormedField K]

private theorem norm_lower_sum_lt
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (f : ℕ → K) (r : ℝ) (hr : 0 < r) (n : ℕ)
    (hf : ∀ i < n, ‖f i‖ < r) :
    ‖∑ i ∈ Finset.range n, f i‖ < r := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact lt_of_le_of_lt (ultra _ _) (max_lt
      (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)) (hf n (Nat.lt_succ_self n)))

/- §7 full-lift-lemma. K can be a valued algebraic closure.
   This argument does not use completeness. -/
theorem distinguished_root_norm
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (P : Polynomial K) (hm : P.Monic)
    (hc : ∀ i < P.natDegree, ‖P.coeff i‖ < 1)
    (z : K) (hz : P.IsRoot z) : ‖z‖ < 1 := by
  by_contra! h
  have hlt := norm_lower_sum_lt ultra (fun i => P.coeff i * z ^ i)
    (‖z‖ ^ P.natDegree) (pow_pos (lt_of_lt_of_le zero_lt_one h) _) P.natDegree
    (by
      intro i hi
      rw [norm_mul, norm_pow]
      calc
        _ < 1 * ‖z‖ ^ i := mul_lt_mul_of_pos_right (hc i hi)
          (pow_pos (lt_of_lt_of_le zero_lt_one h) _)
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ h hi.le)
  change P.eval z = 0 at hz
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
    show P.coeff P.natDegree = 1 from hm, one_mul] at hz
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_pow] at hlt
  exact lt_irrefl _ hlt

/-- The analytic preparation identity is used only on the open ball.
    The coefficient series represents the map of the formal neighbourhood. -/
theorem deformation_fixed_point [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (P : Polynomial K) (hm : P.Monic) (hd : P.natDegree ≠ 0)
    (hc : ∀ i < P.natDegree, ‖P.coeff i‖ < 1)
    (s : PowerSeries K) (u : K → K)
    (prep : ∀ z : K, ‖z‖ < 1 →
      HasSum (fun i : ℕ => s.coeff i * z ^ i) (z + u z * P.eval z)) :
    ∃ z : K, ‖z‖ < 1 ∧ P.IsRoot z ∧ HasSum (fun i : ℕ => s.coeff i * z ^ i) z := by
  have hd' : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hd'
  have hb := distinguished_root_norm ultra P hm hc z hz
  refine ⟨z, hb, hz, ?_⟩
  change P.eval z = 0 at hz
  simpa only [hz, mul_zero, add_zero] using prep z hb

end Q484.Crystal
