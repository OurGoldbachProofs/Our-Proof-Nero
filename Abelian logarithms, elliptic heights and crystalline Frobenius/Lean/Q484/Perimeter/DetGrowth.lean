import Mathlib

namespace Q484.Perimeter
open Real Filter Topology

private theorem logOverIndex :
    Tendsto (fun h : ℕ => log (h:ℝ) / h) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- E = 2^(h+o(h)) implies E ≥ h, including along a subsequence. -/
theorem growth_dominates {ι : Type*} {l : Filter ι} (h E : ι → ℕ)
    (hh : Tendsto h l atTop)
    (growth : Tendsto (fun i => log (E i : ℝ) / h i) l (𝓝 (log 2))) :
    ∀ᶠ i in l, h i ≤ E i := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [hh.eventually (eventually_ge_atTop 1),
    (logOverIndex.comp hh).eventually (gt_mem_nhds (show 0 < log 2 / 2 by linarith)),
    growth.eventually (lt_mem_nhds (show log 2 / 2 < log 2 by linarith))] with i hi hs he
  have h1 : (1:ℝ) ≤ h i := by exact_mod_cast hi
  have hp : (0:ℝ) < h i := by linarith
  have hx : log (h i:ℝ) < log (E i:ℝ) :=
    (div_lt_div_iff_of_pos_right hp).mp (lt_trans hs he)
  have hy := (log_pos_iff (show (0:ℝ) ≤ E i by positivity)).mp
    ((log_nonneg h1).trans_lt hx)
  exact_mod_cast ((log_lt_log_iff hp (by linarith : (0:ℝ) < E i)).mp hx).le

/-- Polynomial growth of the relative denominator exponent costs o(E) bits. -/
theorem detLossSmall (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h : ℕ in atTop, ∀ E B : ℕ, h ≤ E → (B:ℝ)/E ≤ (h:ℝ)^k →
      2 + 2 * (log (1 + (B:ℝ)/E) / log 2) < c * E := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun h : ℕ => (4 + (2 * (k:ℝ) / log 2) * log (h:ℝ)) / h)
      atTop (𝓝 0) := by
    have ha := (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).add
      (logOverIndex.const_mul (2 * (k:ℝ) / log 2))
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using ha
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hc)] with h hh hs
  intro E B he hb
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0:ℝ) < h := by linarith
  have hx : 1 + (B:ℝ)/E ≤ 2 * (h:ℝ)^k := by
    linarith [one_le_pow₀ h1 (n := k)]
  have hz := log_le_log (by positivity) hx
  rw [log_mul (by norm_num) (by positivity), log_pow] at hz
  refine lt_of_le_of_lt ?_ (((div_lt_iff₀ hp).mp hs).trans_le
    (mul_le_mul_of_nonneg_left (by exact_mod_cast he : (h:ℝ) ≤ E) hc.le))
  generalize log (1 + (B:ℝ)/E) = a at hz ⊢
  field_simp
  <;> linarith only [hz]

end Q484.Perimeter
