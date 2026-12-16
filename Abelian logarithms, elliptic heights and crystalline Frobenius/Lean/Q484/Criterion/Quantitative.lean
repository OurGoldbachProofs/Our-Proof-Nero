import Mathlib

namespace Q484.Criterion

/-- Lines 1416–1425 and 1512–1535. Take n = u - 1.
Both small parameters may be chosen equal. -/
theorem quantitative_precision (k E : ℝ) (n : ℕ) (hk : 0 < k)
    (hE : k ^ n * (n.factorial : ℝ) < E) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < ε ∧
      ((1 + θ) * k + ε) ^ n * (n.factorial : ℝ) < E := by
  let f : ℝ → ℝ := fun t => ((1 + t) * k + t) ^ n * (n.factorial : ℝ)
  have hc : Continuous f := by unfold f; fun_prop
  have hzero : f 0 < E := by simpa [f] using hE
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hc (show Continuous (fun _ : ℝ => E) from continuous_const)) 0 hzero
  obtain ⟨t, ht, hmin⟩ := exists_between (lt_min hδ (lt_min hk zero_lt_one))
  refine ⟨t, t, ht, (lt_min_iff.mp (lt_min_iff.mp hmin).2).2, ht, ?_⟩
  have hball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (lt_min_iff.mp hmin).1
  exact hb hball

/-- Lines 1450–1478. Here c = (1 + θ)k and s = u - j.
The final inequality supplies the positive margin for the automorphism count. -/
theorem quantitative_stage (a c ε w s : ℝ)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < ε) (hw : 0 < w) (hws : w ≤ s) :
    ∃ β lam : ℝ, 0 < β ∧ 1 / ((c + ε) * s) < β ∧ β < 1 / (c * w) ∧
      a * c * w < lam ∧ lam < a / β ∧ lam * β < a := by
  have hcw := mul_pos hc hw
  have hgap : c * w < (c + ε) * s :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_of_pos_right c he) hw)
      (mul_le_mul_of_nonneg_left hws (add_pos hc he).le)
  obtain ⟨β, hlow, hhigh⟩ := exists_between (one_div_lt_one_div_of_lt hcw hgap)
  have hβ := lt_trans (one_div_pos.mpr (hcw.trans hgap)) hlow
  have hbudget : a * c * w < a / β := by
    apply (lt_div_iff₀ hβ).mpr
    calc
      a * c * w * β = a * (β * (c * w)) := by ring
      _ < a * 1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hcw).mp hhigh) ha
      _ = a := mul_one a
  obtain ⟨lam, hl, hu⟩ := exists_between hbudget
  exact ⟨β, lam, hβ, hlow, hhigh, hl, hu, (lt_div_iff₀ hβ).mp hu⟩

/-- The factors of the exponent recurrence listed from the last stage back
to the first, with n = u - 1 and c = (1 + θ)k + ε. -/
theorem quantitative_recurrence (c : ℝ) (n : ℕ) :
    (∏ j ∈ Finset.range n, c * ((j : ℝ) + 1)) = c ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

end Q484.Criterion
