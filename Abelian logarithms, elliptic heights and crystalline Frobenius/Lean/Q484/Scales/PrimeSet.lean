import Q484.Scales.PrimeDensity
import Q484.Scales.Primorial
import Q484.Scales.Assembly
import Q484.Scales.Surplus

namespace Q484.Scales
open Filter

theorem eventually_prime_set {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) {c : ℝ} (hc : 0 < c)
    (P : ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, (∀ p ∈ P r, window b r (j r) ≤ p ∧
      p ≤ 2 * window b r (j r)) ∧ (∀ p ∈ P r, Nat.Prime p) ∧
      c * (((Finset.Ioc (window b r (j r)) (2 * window b r (j r))).filter
        Nat.Prime).card : ℝ) ≤ ((P r).card : ℝ)) :
    ∀ᶠ r in atTop, 16 * count b r (j r) ≤ (P r).card ∧
      c * Real.log 2 / 20 * (window b r (j r) : ℝ) ≤
        Real.log ((∏ p ∈ P r, p : ℕ) : ℝ) ∧
      Real.log ((∏ p ∈ P r, p : ℕ) : ℝ) ≤
        2 * (window b r (j r) : ℝ) * Real.log 4 := by
  let a := c * Real.log 2 / 20
  have ha : 0 < a := div_pos (mul_pos hc (Real.log_pos (by norm_num))) (by norm_num)
  have ht : Tendsto (fun r => window b r (j r)) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    exact along_stages hj (P := fun r i => n ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop n))
  have hs : ∀ᶠ r in atTop, 16 / a * (1 + (count b r (j r) : ℝ)) ≤
      (window b r (j r) : ℝ) / Real.log (window b r (j r)) := by
    refine along_stages hj (P := fun r i => 16 / a * (1 + (count b r i : ℝ)) ≤
      (window b r i : ℝ) / Real.log (window b r i)) ?_
    intro i _
    simpa only [count, window, Nat.cast_pow] using
      eventually_surplus b (step b i) hb (step_pos hb i) (16 / a) (by positivity)
  filter_upwards [hP, hs, ht.eventually eventually_prime_density,
    ht.eventually (eventually_ge_atTop 2)] with r h s density hy
  let y := window b r (j r)
  have hcard : a * ((y : ℝ) / Real.log y) ≤ ((P r).card : ℝ) := by
    rw [show a = c * (Real.log 2 / 20) by unfold a; ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left density hc.le).trans h.2.2
  obtain ⟨hl, hu⟩ := log_prime_product_bounds (y := y) hy h.1 h.2.1
  refine ⟨?_, ?_, hu⟩
  · have hm := (mul_le_mul_of_nonneg_left s ha.le).trans hcard
    rw [← mul_assoc, mul_comm a (16 / a), div_mul_cancel₀ _ ha.ne'] at hm
    have hn : (16 : ℝ) * (count b r (j r) : ℝ) ≤ ((P r).card : ℝ) := by linarith
    exact_mod_cast hn
  · have hy' : 1 < (y : ℝ) := by exact_mod_cast (show 1 < y from hy)
    have hp := Real.log_pos hy'
    have hm := mul_le_mul_of_nonneg_right hcard hp.le
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne'] at hm
    exact hm.trans hl

end Q484.Scales
