import Mathlib
open Filter Finset
namespace Gaps.Sieve

theorem log_cost_bound {D T : ℕ} (hD : D ≠ 0) (hT : 0 < (T : ℝ)) :
    (∑ p ∈ D.primeFactors, Real.log p / ((p : ℝ) - 1)) ≤
      T + 1 + Real.log D / T := by
  have pos : ∀ p ∈ D.primeFactors, (1 : ℝ) < p := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have sumlog : (∑ p ∈ D.primeFactors, Real.log p) ≤ Real.log D := by
    have H : (∏ p ∈ D.primeFactors, (p : ℝ)) ≤ D := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Nat.prod_primeFactors_dvd D))
    have P : 0 < ∏ p ∈ D.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp => zero_lt_one.trans (pos p hp)
    have L := Real.log_le_log P H
    rw [Real.log_prod (fun p hp => (zero_lt_one.trans (pos p hp)).ne')] at L
    exact L
  have small : D.primeFactors.filter (fun p => p ≤ T) ⊆ range (T + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  calc
    _ ≤ ∑ p ∈ D.primeFactors, ((if p ≤ T then (1 : ℝ) else 0) + Real.log p / T) := by
      refine sum_le_sum fun p hp => ?_
      have h := pos p hp
      have l := Real.log_nonneg h.le
      split
      · exact le_add_of_le_of_nonneg
          ((div_le_one (sub_pos.mpr h)).mpr (Real.log_le_sub_one_of_pos (zero_lt_one.trans h)))
          (div_nonneg l hT.le)
      · next g =>
        rw [zero_add]
        have v : (T : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge g)
        exact div_le_div_of_nonneg_left l hT (by linarith)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_boole, ← Finset.sum_div]
      have b := card_le_card small
      rw [card_range] at b
      exact add_le_add (by exact_mod_cast b) (div_le_div_of_nonneg_right sumlog hT.le)

theorem log_cost (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ D : ℕ, D ≠ 0 → (D : ℝ) ≤ (N : ℝ)^A →
      (∑ p ∈ D.primeFactors, Real.log p / ((p : ℝ) - 1)) ≤ ε * Real.log N := by
  obtain ⟨T,h⟩ := exists_nat_gt (max 0 (2*A/ε))

  have ht : (0 : ℝ) < T := (le_max_left _ _).trans_lt h
  have ha : A / T ≤ ε / 2 := by
    have H := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt h)
    rw [div_le_iff₀ ht]
    linarith
  have grow : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop (2*((T:ℝ)+1)/ε)),
    eventually_ge_atTop (1:ℕ)] with N hn n D hD bound
  have one : (1:ℝ) ≤ N := by exact_mod_cast n
  have l := Real.log_le_log (show 0 < (D:ℝ) by positivity) bound
  rw [Real.log_rpow (zero_lt_one.trans_le one)] at l
  apply (log_cost_bound hD ht).trans
  have hs := (div_le_iff₀ hε).mp hn
  have hl := div_le_div_of_nonneg_right l ht.le
  rw [mul_div_right_comm] at hl
  linarith [hl.trans (mul_le_mul_of_nonneg_right ha (Real.log_nonneg one))]

#print axioms log_cost
end Gaps.Sieve
