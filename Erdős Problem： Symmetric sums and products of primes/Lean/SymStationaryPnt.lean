import SymStationary
open MeasureTheory Filter Topology Asymptotics
open scoped ENNReal Classical
namespace SymPrime
theorem prime_asymptotic :
    Tendsto (fun n : ℕ => (p n : ℝ) / (n * Real.log n)) atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one _).mp Nat.isEquivalent_primeCounting
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have pn : Tendsto (fun n => (p n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((Nat.nth_strictMono Nat.infinite_setOf_prime).tendsto_atTop.comp
      (show Tendsto (fun n : ℕ => n-1) atTop atTop by
        rw [tendsto_atTop]
        intro b
        filter_upwards [eventually_ge_atTop (b+1)] with n hn using by omega))
  have A : Tendsto (fun n : ℕ => (n : ℝ) / (p n / Real.log (p n))) atTop (𝓝 1) := by
    apply (he.comp pn).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,Nat.floor_natCast,Nat.primeCounting_eq_primeCounting'_succ,p]
    simp [Nat.primeCounting',Nat.count_succ, Nat.nth_mem_of_infinite Nat.infinite_setOf_prime,
      show Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)) = n-1 from Nat.primeCounting'_nth_eq _, Nat.sub_add_cancel hn]
  have lp := Real.tendsto_log_atTop.comp pn
  have small : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num) |>.tendsto_div_nhds_zero
  have B := ((A.log one_ne_zero).div_atTop lp).add
    (tendsto_const_nhds (x := (1:ℝ)) |>.sub (small.comp lp))
  have D := (A.mul B).inv₀ (by simp)
  simp only [zero_add,sub_zero,mul_one,inv_one] at D
  apply D.congr'
  filter_upwards [pn.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with n hp hn
  have h : (1:ℝ)<n := by exact_mod_cast hn
  have u := Real.log_pos hp
  have v := Real.log_pos h
  simp only [Function.comp_apply]
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  have eq : (Real.log n - (Real.log (p n) - Real.log (Real.log (p n)))) / Real.log (p n) +
      (1 - Real.log (Real.log (p n)) / Real.log (p n)) = Real.log n / Real.log (p n) := by
    field_simp; ring
  rw [eq]
  field_simp
end SymPrime
