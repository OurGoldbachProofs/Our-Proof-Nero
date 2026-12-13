import GapsSieveBase
open Finset
namespace Gaps.Sieve
variable {K N W : ℕ}

private theorem update_mul_bound (i : Fin K) (d : Fin K → ℕ) (u : ℕ) (hu : 1 ≤ u) :
    (∏ k, (d k : ℝ)) ≤ (d i : ℝ) * ∏ k, ((Function.update d i u) k : ℝ) := by
  calc
    _ = (d i : ℝ) * ∏ k ∈ univ.erase i, (d k : ℝ) :=
      (mul_prod_erase _ (fun k => (d k : ℝ)) (mem_univ i)).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← mul_prod_erase _ (fun k => ((Function.update d i u) k : ℝ)) (mem_univ i)]
      rw [Function.update_self]
      apply le_trans _ (le_mul_of_one_le_left (by positivity) (show (1 : ℝ) ≤ u by exact_mod_cast hu))
      exact le_of_eq (prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)])

theorem pair_prod_bound {i j : Fin K} (hne : i ≠ j) (d : Fin K → ℕ) (u v : ℕ)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hi : d i ≤ ⌊(N:ℝ)^(1/5:ℝ)⌋₊) (hj : d j ≤ ⌊(N:ℝ)^(1/5:ℝ)⌋₊)
    (hs : (∏ k, ((Function.update (Function.update d i u) j v) k : ℝ)) ≤ (N:ℝ)^(1/20:ℝ)) :
    (∏ k, (d k:ℝ)) ≤ (N:ℝ)^(9/20:ℝ) := by
  have h := update_mul_bound j (Function.update d i u) v hv
  rw [Function.update_of_ne hne.symm] at h
  have a := (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp hi
  have b := (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp hj
  calc
    _ ≤ _ := update_mul_bound i d u hu
    _ ≤ (N:ℝ)^(1/5:ℝ) * ((N:ℝ)^(1/5:ℝ) * (N:ℝ)^(1/20:ℝ)) :=
      mul_le_mul a (h.trans (mul_le_mul b hs (by positivity) (by positivity)))
        (by positivity) (by positivity)
    _ = _ := by
      rcases N.eq_zero_or_pos with rfl | hn
      · norm_num [Real.zero_rpow]
      have hp : (0 : ℝ) < N := by positivity
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num

theorem pair_coord_bound (hN : 1 < N) {d : Fin K → ℕ} (hd : d ∈ box K W N)
    (hy : y N d ≠ 0) (k : Fin K) : d k ≤ ⌊(N:ℝ)^(1/20:ℝ)⌋₊ := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hp (i : Fin K) : (1 : ℝ) ≤ d i := by
    exact_mod_cast (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hd i)).1).1
  apply Nat.le_floor
  apply (Real.log_le_log_iff (zero_lt_one.trans_le (hp k)) (by positivity)).mp
  rw [Real.log_rpow (by positivity)]
  apply (div_le_iff₀ (Real.log_pos hn)).mp
  apply le_trans (single_le_sum (f := fun i => Real.log (d i) / Real.log N)
    (fun i _ => div_nonneg (Real.log_nonneg (hp i)) (Real.log_pos hn).le) (mem_univ k))
  by_contra! bad
  apply hy
  unfold y taper
  rw [max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr bad.le) (by norm_num))), zero_mul]

#print axioms pair_prod_bound
#print axioms pair_coord_bound
end Gaps.Sieve
