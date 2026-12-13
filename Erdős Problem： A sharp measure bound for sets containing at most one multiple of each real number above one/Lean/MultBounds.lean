import MultTable
import MultTail
open scoped ENNReal
namespace Multiples
set_option maxHeartbeats 800000

private theorem finite_bound {w : ℝ → ℝ} {y k : ℝ} {n : ℕ}
    (nn : ∀ x, 0 ≤ w x)
    (h : k ≤ ∑ m ∈ Finset.range n, w (y/m)/m) : ENNReal.ofReal k ≤ W w y := by
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => div_nonneg (nn _) (by positivity))]
  exact sum_le_tsum _

private theorem high_bound {T y : ℝ} (hy : 7 < y) :
    ENNReal.ofReal (1 + 1/500) ≤ W (weight T) y := by
  refine finite_bound (n := ⌈y⌉₊) (fun x => Table.zero (x := x)) (tail_bound (weight T) (fun x => Table.zero (x := x)) ?_ hy)
  intro x hx
  unfold weight
  simp only [cutoff, hx, true_and, mul_ite, mul_one, mul_zero]
  apply le_trans _ (le_add_of_nonneg_right (by split <;> norm_num))
  exact le_add_of_nonneg_right (by split <;> norm_num)

theorem large_bound {T y : ℝ} (hy : 1 < y) (ht : y ≤ T) : 1 ≤ W (weight T) y := by
  rw [← ENNReal.ofReal_one]
  rcases le_or_gt y 7 with h|h
  · exact finite_bound (fun _ => Table.zero) (table_bound hy h ht)
  exact (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 1 + 1/500)).trans (high_bound h)

theorem full_bound {y : ℝ} (hy : 1 < y) : 1 ≤ W (weight (27/4)) y := by
  have he : weight (27/4) = weight (max y (27/4)) := by
    funext x
    simp [weight]
  rw [he]
  exact large_bound hy (le_max_left _ _)

theorem outside_bound {y : ℝ} (hy : 1 < y) (ho : y ∉ equalitySet) :
    ENNReal.ofReal (1+1/500) ≤ W (weight (27/4)) y := by
  rcases le_or_gt y 7 with h|h
  · exact finite_bound (fun _ => Table.zero) (table_gap hy h ho)
  exact high_bound h

theorem third_bound {T y : ℝ} (hy : 1 < y) (ht : y ≤ T) (hT : T ≤ 5) :
    1 ≤ W smallWeight y + ENNReal.ofReal (1/6) *
      (Set.Ioc (9/2) T).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  conv_lhs => rw [← ENNReal.ofReal_one]
  rcases le_or_gt y (9/2) with h|h
  · exact (finite_bound (n := 7) (w := smallWeight) (y := y) (fun x => Table.szero (x := x)) (small_table hy h)).trans le_self_add
  rw [Set.indicator_of_mem (show y ∈ Set.Ioc (9/2) T from ⟨h,ht⟩), mul_one]
  have hsum : ENNReal.ofReal 1 = ENNReal.ofReal (5/6) + ENNReal.ofReal (1/6) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hsum]
  exact add_le_add (finite_bound (n := 7) (w := smallWeight) (y := y) (fun x => Table.szero (x := x)) (small_last h (ht.trans hT))) le_rfl
#print axioms large_bound
#print axioms full_bound
#print axioms outside_bound
#print axioms third_bound
end Multiples
