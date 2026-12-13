import LebChebSing
open Real Filter
open scoped Real BigOperators Topology
noncomputable section
namespace Leb.Examples

def correctedPartial (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n + Real.log 2 +
   (∑ k ∈ Finset.range (n-1), Real.log (((k:ℝ)+1+1)/(k+1)) / (2*(k+1)+1)) +
   1/(12*(n:ℝ)^2)

theorem correctedPartial_diff {n : ℕ} (hn : 1 ≤ n) :
    correctedPartial n - correctedPartial (n+1) =
      (2*(n:ℝ)/(2*n+1))*Real.log (((n:ℝ)+1)/n) - 1/(n+1) +
        1/(12*(n:ℝ)^2) - 1/(12*((n:ℝ)+1)^2) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  unfold correctedPartial
  rw [Nat.add_sub_cancel, show Finset.range n = Finset.range ((n-1)+1) by
    rw [Nat.sub_add_cancel hn], Finset.sum_range_succ, harmonic_succ]
  push_cast [Nat.cast_sub hn]
  rw [sub_add_cancel,Real.log_div (by positivity) pos.ne']
  field_simp; ring

theorem correctedPartial_eq {n : ℕ} (hn : 1 ≤ n) :
    correctedPartial n =
      2 * (∑ k ∈ Finset.range n, (Real.eulerMascheroniConstant + Real.log (2 * (k + 1 : ℝ))) /
        (4 * (k + 1 : ℝ)^2 - 1)) +
      ((harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant) +
      (Real.eulerMascheroniConstant + Real.log (2*(n:ℝ))) / (2*(n:ℝ)+1) +
      1/(12*(n:ℝ)^2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [correctedPartial]
    <;> ring
  | succ n hn ih =>
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    have denom : 4*((n:ℝ)+1)^2-1 = (2*(n:ℝ)+1)*(2*((n:ℝ)+1)+1) := by ring
    rw [← sub_sub_cancel (correctedPartial n) (correctedPartial (n+1)), correctedPartial_diff hn, ih,
        Finset.sum_range_succ, harmonic_succ]
    push_cast
    rw [denom,Real.log_div (by positivity) pos.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) pos.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (show (n:ℝ)+1 ≠ 0 by positivity)]
    field_simp
    <;> ring

theorem correction_small (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => 1/(c*(n:ℝ)^d)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

theorem correctedPartial_limit :
    Tendsto correctedPartial atTop (𝓝 (constant * π^2/8)) := by
  have h₁ : Tendsto (fun n : ℕ =>
      (Real.eulerMascheroniConstant + Real.log (2*(n:ℝ))) / (2*(n:ℝ)+1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp ht
    have hg := (tendsto_const_nhds (x := Real.eulerMascheroniConstant)).div_atTop
      (show Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop from
        tendsto_atTop_mono (fun n => by simp) ht)
    simpa [Function.comp_def,add_div] using hg.add hl
  have h₂ := (constant_summable.hasSum.tendsto_sum_nat.const_mul 2).add
    (Real.tendsto_harmonic_sub_log.sub (tendsto_const_nhds (x := Real.eulerMascheroniConstant)))
  have h₃ := (h₂.add h₁).add (correction_small 12 (by norm_num) 2 (by decide))
  rw [sub_self,add_zero,add_zero,add_zero] at h₃
  unfold constant
  rw [show ∀ t : ℝ, 16 / π^2 * t * π^2 / 8 = 2*t by
    intro t; field_simp; ring]
  exact h₃.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (correctedPartial_eq hn).symm)

#print axioms correctedPartial_limit
end Leb.Examples
