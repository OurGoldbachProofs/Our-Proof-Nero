import Q484.Local.JointHeight
import Q484.Local.PlaceProduct

namespace Q484.Local

open NumberField Module

/-- JointHeight specialized to Mathlib's number-field normalization.
The finite place values already include local degrees. -/
theorem number_field_joint_height {K : Type*} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (B t c : ℕ)
    (h2 : ∀ v : FinitePlace K, v ∉ s → v ((2 : K) ^ B) = 1)
    (hf : ∀ v : FinitePlace K, v ∉ s → v ((t.factorial : K) ^ c) = 1)
    (b y : FinitePlace K → ℝ) (a z : InfinitePlace K → ℝ)
    (X Y A : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ v ∈ s, 0 ≤ b v) (ha' : ∀ v, 0 ≤ a v)
    (hfin : ∀ v ∈ s, y v ≤ max (v ((2 : K) ^ B))⁻¹
      ((2 : ℝ) ^ b v * (v ((t.factorial : K) ^ c))⁻¹))
    (hinf : ∀ v, z v ≤ (2 : ℝ) ^ a v + c * (X * ((2 : ℝ) ^ a v * Y + 1))) :
    (∑ v ∈ s, Real.log (max 1 (y v)) / finrank ℚ K) +
      (∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * Real.log (max 1 (z v))) ≤
      (B + (∑ v ∈ s, b v / finrank ℚ K) + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 +
        (∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * a v) + A) * Real.log 2 := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcost := finite_integer_binary_cost (K := K) (2 ^ B) (by positivity) s (by simpa using h2)
  have hfact := finite_integer_binary_cost (K := K) (t.factorial ^ c)
    (pow_ne_zero _ (Nat.factorial_ne_zero _)) s (by simpa using hf)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hcost hfact
  rw [Real.log_pow, mul_div_cancel_right₀ _ ht.ne'] at hcost
  have vp (v : FinitePlace K) (x : K) (h : x ≠ 0) : 0 < v x := by
    exact lt_of_le_of_ne (NonnegHomClass.apply_nonneg v x) (Ne.symm ((map_ne_zero v).mpr h))
  have hunit (v : FinitePlace K) (n : ℕ) (hn : n ≠ 0) :
      0 ≤ -Real.log (v (n : K)) / Real.log 2 := by
    apply div_nonneg _ ht.le
    apply neg_nonneg.mpr
    apply Real.log_nonpos (by exact (vp v (n : K) (by exact_mod_cast hn)).le)
    exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one (by simp) (map_one v)
  have hlog {r u : ℝ} (hu : 0 ≤ u) (hr : r ≤ (2 : ℝ) ^ u) :
      Real.log (max 1 r) ≤ u * Real.log 2 := by
    have h := max_le (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hu) hr
    simpa only [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] using
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 r)) h
  have hf' : (∑ v ∈ s, Real.log (max 1 (y v)) / finrank ℚ K) ≤
      (B + (∑ v ∈ s, b v / finrank ℚ K) + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2) * Real.log 2 := by
    rw [← hcost, ← hfact, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← add_div, ← add_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hd := hunit v (2 ^ B) (by positivity)
    have hg := hunit v (t.factorial ^ c) (pow_ne_zero _ (Nat.factorial_ne_zero _))
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hd hg
    have h := hb v hv
    refine hlog (by linarith) ((hfin v hv).trans ?_)
    rw [inverse_binary_cost (vp v ((2 : K) ^ B) (pow_ne_zero _ (by norm_num))),
      inverse_binary_cost (vp v ((t.factorial : K) ^ c) (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero t))),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact max_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hi : (∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * Real.log (max 1 (z v))) ≤
      ((∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * a v) + A) * Real.log 2 := by
    calc
      _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) / finrank ℚ K * ((a v + A) * Real.log 2) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply hlog (add_nonneg (ha' v) ha)
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact arch_joint_height_entry (ha' v) hx hc (hinf v)
      _ = _ := by
        simp only [← mul_assoc, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib,
          infinite_weight_normalized, one_mul]
  linarith

end Q484.Local



