import MultBudget
open Set MeasureTheory
open scoped ENNReal
namespace Multiples

set_option maxHeartbeats 800000 in
theorem excess_real {S : Set ℝ} (hs : MeasurableSet S) (ha : Admissible S)
    (all : ∀ x ∈ S, 1 ≤ W (weight (27/4)) x)
    (outside : ∀ x ∈ S, x ∉ equalitySet → ENNReal.ofReal (1+1/500) ≤ W (weight (27/4)) x) :
    volume.real (S \ exchange (27/4)) ≤ 2099 * (1141/720 - volume.real S) := by
  have le := (covered hs all).trans (total_budget hs ha)
  have fs : volume S ≠ ∞ := ne_of_lt (le.trans_lt ENNReal.ofReal_lt_top)
  have fi : volume (S ∩ equalitySet) ≠ ∞ := measure_ne_top_of_subset inter_subset_left fs
  have fu : volume (S \ equalitySet) ≠ ∞ := measure_ne_top_of_subset sdiff_subset fs
  have fa : volume (Ioc (20/3 : ℝ) (27/4) \ S) ≠ ∞ := measure_ne_top_of_subset sdiff_subset (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have fb : volume (Ioc (9/2 : ℝ) (14/3) \ S) ≠ ∞ := measure_ne_top_of_subset sdiff_subset (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have a := ENNReal.toReal_mono ENNReal.ofReal_ne_top (cost_outside hs ha all outside)
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top (cost_holes hs ha all)
  have c := ENNReal.toReal_mono (by finiteness) (excess ha)
  have d := measureReal_inter_add_sdiff equality_meas fs
  have e := ENNReal.toReal_nonneg (a := volume (Ioc (20/3 : ℝ) (27/4) \ S))
  have f := ENNReal.toReal_nonneg (a := volume (S \ equalitySet))
  rw [ENNReal.toReal_add fs (by finiteness)] at a
  rw [ENNReal.toReal_add fi (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at b
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add fu (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness)
      (by finiteness)] at c
  unfold Measure.real at d ⊢
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal] at a b c
  linarith only [a,b,c,d,e,f]
#print axioms excess_real
end Multiples
