import Mathlib
open Filter Real
namespace Gaps.Overlap

theorem scales (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∃ z D : ℕ,
      2 ≤ z ∧ z ≤ N ∧ b * log N ≤ log z ∧ log z ≤ c * log N ∧ 1 < D ∧
      2 * (2*K:ℝ) * log z ≤ log D / 2 ∧
      (D:ℝ)^8 * log N ^ (2*K) ≤ N := by
  let a := min c (1/(128*((K:ℝ)+1)))
  have ha : 0 < a := by unfold a; positivity
  have hb : 128*((K:ℝ)+1)*a ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 128*((K:ℝ)+1))).mp (min_le_right _ _)
  have ha1 : a ≤ 1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨a/2,by positivity,?_⟩
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_id_atTop.const_mul_left (2*(K:ℝ))).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [ht.eventually small, (ht.const_mul_atTop ha).eventually
    (eventually_ge_atTop (2*log 2)), eventually_ge_atTop 2] with N hs hl hn
  have hn1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have lp := log_pos hn1
  change 2 * log 2 ≤ a * log N at hl
  change ‖2*(K:ℝ)*log (log N)‖ ≤ 1/2 * ‖log N‖ at hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos lp] at hs
  let z := ⌊exp (a * log N)⌋₊
  have hz : 2 ≤ z := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, ← log_le_log_iff (by norm_num) (exp_pos _), log_exp]
    linarith [log_pos (by norm_num : (1:ℝ)<2)]
  have hz1 : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have lz := log_pos hz1
  have upper : log z ≤ a * log N := by
    simpa using log_le_log (by linarith : 0 < (z:ℝ)) (Nat.floor_le (exp_pos (a*log N)).le)
  refine ⟨z,z^(8*(K+1)),hz,?_,?_,upper.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) lp.le),one_lt_pow₀ (by omega : 1 < z) (by omega),?_,?_⟩
  · have h := upper.trans (mul_le_of_le_one_left lp.le ha1)
    exact_mod_cast (log_le_log_iff (by linarith : 0 < (z:ℝ)) (by linarith : 0 < (N:ℝ))).mp h
  · have h : exp (a*log N) ≤ 2*z := by
      have lt : exp (a*log N) < (z:ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have g := log_le_log (exp_pos _) h
    rw [log_exp,log_mul (by norm_num) (by linarith)] at g
    linarith
  · rw [Nat.cast_pow,log_pow]
    push_cast
    linarith
  · rw [Nat.cast_pow,← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    have t := mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 128*((K:ℝ)+1))
    have u := mul_le_mul_of_nonneg_right hb lp.le
    linarith [le_trans (le_abs_self _) hs]
#print axioms scales
end Gaps.Overlap
