import Mathlib
open Filter Topology
namespace GapsApp

private theorem inc_pos (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, f n + 1 ≤ f (n+1)) :
    ∀ᶠ n in atTop, 0 < f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have b : ∀ n ≥ N, f N + (n : ℝ) - N ≤ f n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih => push_cast; linarith [hN n hn]
  obtain ⟨m,hm⟩ := exists_nat_gt ((N : ℝ) - f N)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop N] with n h1 h2
  linarith [b n h2,show (m : ℝ) ≤ n by exact_mod_cast h1]

private theorem incr (n : ℕ) (hn : 1 < n) :
    Real.log n ≤ ((n:ℝ)+1)*Real.log (n+1) - n*Real.log n ∧
    ((n:ℝ)+1)*Real.log (n+1) - n*Real.log n ≤ Real.log n + 2 := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have m := Real.log_le_log hp (show (n:ℝ) ≤ n+1 by linarith)
  have e := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at e
  have t := mul_le_mul_of_nonneg_right e hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at t
  have u : Real.log ((n:ℝ)+1) - Real.log n ≤ 1 := by nlinarith
  constructor <;> nlinarith

private theorem logs : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

variable {a : ℕ → ℤ} {D : ℕ → ℕ}
  (step : ∀ n, a (n+1) = a n + D n)
include step

private theorem lower {b c : ℝ} (h : c < b)
    (hd : ∀ᶠ n : ℕ in atTop, b * Real.log n ≤ D n) :
    ∀ᶠ n : ℕ in atTop, c < (a n : ℝ) / (n * Real.log n) := by
  have aux := logs.eventually_ge_atTop ((2*|c|+1)/(b-c))
  have f := inc_pos (fun n => (a n:ℝ) - c * (n * Real.log n)) (by
    filter_upwards [eventually_gt_atTop 1,hd,aux] with n hn hd' hx
    have t := (div_le_iff₀ (sub_pos.mpr h)).mp hx
    obtain ⟨l,u⟩ := incr n hn
    simp only [step,Int.cast_add,Int.cast_natCast,Nat.cast_add,Nat.cast_one]
    rcases le_total 0 c with pos | neg
    · rw [abs_of_nonneg pos] at t
      linarith [mul_le_mul_of_nonneg_left u pos]
    · linarith [mul_le_mul_of_nonpos_left l neg, abs_nonneg c])
  filter_upwards [f,eventually_gt_atTop 1] with n hf hn
  have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  exact (lt_div_iff₀ (by positivity)).2 (sub_pos.mp hf)

theorem growth (hD : Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n)) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨b,hb,hb'⟩ := exists_between hc
    apply lower step hb
    filter_upwards [hD.eventually (Ioi_mem_nhds hb'), eventually_gt_atTop 1] with n he hn
    exact ((lt_div_iff₀ (Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn))).mp he).le
  · intro c hc
    obtain ⟨b,hb,hb'⟩ := exists_between hc
    have f := inc_pos (fun n => c * (n * Real.log n) - (a n:ℝ)) (by
      filter_upwards [eventually_gt_atTop 1,hD.eventually (Iio_mem_nhds hb),
        logs.eventually_ge_atTop (1/(c-b))] with n hn hd hx
      have t := (div_le_iff₀ (sub_pos.mpr hb')).mp hx
      have e := (div_lt_iff₀ (Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn))).mp hd
      simp only [step,Int.cast_add,Int.cast_natCast,Nat.cast_add,Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_left (incr n hn).1 (show 0 ≤ c by linarith)])
    filter_upwards [f,eventually_gt_atTop 1] with n hf hn
    have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    exact (div_lt_iff₀ (by positivity)).2 (sub_pos.mp hf)

theorem no_linear (ha : Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n)) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c) (hD : ∀ᶠ n : ℕ in atTop, c*n ≤ D n) : False := by
  have h : ∀ᶠ n : ℕ in atTop, 3 * Real.log n ≤ D n := by
    filter_upwards [hD,tendsto_natCast_atTop_atTop.eventually
      (Real.isLittleO_log_id_atTop.bound (show 0 < c / 3 by positivity))] with n hn hx
    simp only [id,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))] at hx
    linarith [le_abs_self (Real.log n)]
  obtain ⟨n,h1,h2⟩ := ((lower step (show (2:ℝ) < 3 by norm_num) h).and
    (ha.eventually (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num)))).exists
  exact lt_asymm h1 h2

#print axioms growth
#print axioms no_linear
end GapsApp
