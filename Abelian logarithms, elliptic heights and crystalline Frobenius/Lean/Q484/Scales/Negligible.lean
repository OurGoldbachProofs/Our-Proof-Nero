import Q484.Scales.Limits
import Q484.Scales.Primorial
import Q484.Scales.PrimeDensity
import Q484.Scales.Surplus

namespace Q484.Scales
open Filter Asymptotics Q484.Main

theorem window_top_stages {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) :
    Tendsto (fun r => window b r (j r)) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  exact along_stages hj (P := fun r i => n ≤ window b r i)
    (fun i _ => (window_top hb i).eventually (eventually_ge_atTop n))

theorem log_product_littleO {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) (P : ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, (∀ l ∈ P r, window b r (j r) ≤ l ∧
      l ≤ 2 * window b r (j r)) ∧ (∀ l ∈ P r, Nat.Prime l)) :
    (fun r => Real.log ((∏ l ∈ P r, l : ℕ) : ℝ)) =o[atTop]
      (fun r => Real.log (stageSize d (level b d r) (j r) : ℝ)) := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [hP, (window_top_stages hb hj).eventually (eventually_ge_atTop 6),
    (scale_limits hb hj).2.2.1.def hε] with r hp hy hm
  have h := log_prime_product_bounds (by omega : 2 ≤ window b r (j r)) hp.1 hp.2
  have hy' : (6:ℝ) ≤ window b r (j r) := by exact_mod_cast hy
  have hl := Real.log_nonneg (show (1:ℝ) ≤ window b r (j r) by linarith)
  refine le_trans ?_ hm
  rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg (Nat.cast_nonneg _) hl).trans h.1),
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine h.2.trans ?_
  have hh : 2 * Real.log 4 ≤ (window b r (j r) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  rw [mul_comm 2, mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem exceptional_budget {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∀ᶠ r in atTop, A * (1 + (count b r (j r) : ℝ)) ≤
      c * (((Finset.Ioc (window b r (j r)) (2 * window b r (j r))).filter
        Nat.Prime).card : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < c * (Real.log 2 / 20) := by positivity
  have hs : ∀ᶠ r in atTop, A / (c * (Real.log 2 / 20)) * (1 + (count b r (j r) : ℝ)) ≤
      (window b r (j r) : ℝ) / Real.log (window b r (j r)) := by
    refine along_stages hj (P := fun r i => A / (c * (Real.log 2 / 20)) *
      (1 + (count b r i : ℝ)) ≤ (window b r i : ℝ) / Real.log (window b r i)) ?_
    intro i _
    simpa only [count, window, Nat.cast_pow] using
      eventually_surplus b (step b i) hb (step_pos hb i) _ (div_pos hA ha)
  filter_upwards [hs, (window_top_stages hb hj).eventually eventually_prime_density] with r h hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hc.le)
  rw [← mul_assoc, mul_comm (c * _)]
  rw [div_mul_eq_mul_div] at h
  exact (div_le_iff₀ ha).mp h

end Q484.Scales
