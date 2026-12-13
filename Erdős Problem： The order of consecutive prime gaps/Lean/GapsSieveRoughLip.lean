import GapsSieveRoughInsert
open Finset
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}
theorem rough_taper (s t : ℝ) : |taper s - taper t| ≤ 54 * |s-t| := by
  unfold taper
  apply le_trans (abs_max_sub_max_le_max _ _ _ _)
  refine max_le (by rw [sub_self,abs_zero]; positivity) ?_
  apply le_trans (abs_min_sub_min_le_max _ _ _ _)
  refine max_le (by rw [sub_self,abs_zero]; positivity) ?_
  rw [show (1 / 20 - s) / (1 / 20 - 1 / 32) - (1 / 20 - t) / (1 / 20 - 1 / 32)
    = (-160/3)*(s-t) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

theorem rough_varG (K : ℕ) {s : ℝ} (hs : 0 ≤ s) : |varG K s| ≤ 1 := by
  have := varA_nonneg K
  unfold varG
  rw [abs_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))

theorem rough_varG_diff (K : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |varG K s - varG K t| ≤ varA K * |s-t| := by
  have ha := varA_nonneg K
  have hs' : 1 ≤ 1 + varA K * s := le_add_of_nonneg_right (by positivity)
  have ht' : 1 ≤ 1 + varA K * t := le_add_of_nonneg_right (by positivity)
  unfold varG
  rw [div_sub_div _ _ (by linarith : 1 + varA K*s ≠ 0) (by linarith : 1 + varA K*t ≠ 0),
    show 1 * (1 + varA K*t) - (1 + varA K*s)*1 = -(varA K*(s-t)) by ring,
    abs_div,abs_neg,abs_mul,abs_of_nonneg ha]
  exact div_le_self (by positivity) (le_trans (one_le_mul_of_one_le_of_one_le hs' ht') (le_abs_self _))

theorem rough_shift {N p : ℕ} (hN : 1 < N) (hp : p.Prime)
    (d : Fin K → ℕ) (hd : ∀ j, 0 < d j) (i : Fin K) :
    |y N d - y N (Function.update d i (p*d i))| ≤
      (54 + varA K) * (Real.log p / Real.log N) := by
  let t : Fin K → ℝ := fun j => Real.log (d j) / Real.log N
  let u := Real.log p / Real.log N
  have hn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN.le)
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) hn
  have ht : ∀ j, 0 ≤ t j := fun j => div_nonneg (Real.log_nonneg (by exact_mod_cast hd j)) hn
  have change : ∀ j, Real.log (Function.update d i (p*d i) j) / Real.log N =
      Function.update t i (t i + u) j := by
    intro j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self,Nat.cast_mul,Real.log_mul
        (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr (hd i).ne')]
      unfold t u
      ring
    · simp [h,t]
  have hi : i ∈ (univ : Finset (Fin K)) := mem_univ _
  unfold y
  simp only [change]
  change |taper (∑ j, t j) * (∏ j, varG K (t j)) - _| ≤ (54 + varA K) * u
  rw [← add_sum_erase _ _ hi, ← mul_prod_erase _ _ hi,
      ← add_sum_erase univ (Function.update t i (t i + u)) hi,
      ← mul_prod_erase univ (fun j => varG K (Function.update t i (t i + u) j)) hi]
  have es : (∑ j ∈ univ.erase i, Function.update t i (t i + u) j) = ∑ j ∈ univ.erase i, t j :=
    sum_congr rfl fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  have ep : (∏ j ∈ univ.erase i, varG K (Function.update t i (t i + u) j)) =
      ∏ j ∈ univ.erase i, varG K (t j) :=
    prod_congr rfl fun _ hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [Function.update_self,es,ep]
  set z := ∑ j ∈ univ.erase i, t j
  set v := ∏ j ∈ univ.erase i, varG K (t j)
  have hv : |v| ≤ 1 := by
    unfold v
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => rough_varG K (ht j))
  have hz := rough_taper (t i + z) (t i + u + z)
  rw [show t i + z - (t i + u + z) = -u by ring,abs_neg,abs_of_nonneg hu] at hz
  have hg := rough_varG_diff K (ht i) (add_nonneg (ht i) hu)
  rw [show t i - (t i + u) = -u by ring,abs_neg,abs_of_nonneg hu] at hg
  have htp : |taper (t i + u + z)| ≤ 1 := by
    unfold taper
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  rw [← mul_assoc,← mul_assoc,← sub_mul,abs_mul,add_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) hv)
  rw [show taper (t i + z) * varG K (t i) - taper (t i + u + z) * varG K (t i + u) =
    (taper (t i + z) - taper (t i + u + z)) * varG K (t i) +
    taper (t i + u + z) * (varG K (t i) - varG K (t i + u)) by ring]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (rough_varG K (ht i))).trans hz
  · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) htp).trans hg
#print axioms rough_shift
end
end Gaps.Sieve
