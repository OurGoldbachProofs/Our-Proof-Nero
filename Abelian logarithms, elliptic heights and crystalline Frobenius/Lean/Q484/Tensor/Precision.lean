import Mathlib

namespace Q484.Tensor
open Filter Asymptotics

variable {ι : Type*} {l : Filter ι}

-- Lines 263–269. Changing the logarithm base scales both sides equally.
theorem precision_growth (m D R : ι → ℝ) (a c : ℝ)
    (hm : Tendsto m l atTop) (hp : ∀ᶠ i in l, 0 < D i ∧ 0 < R i)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hd : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i))) :
    ∀ᶠ i in l, m i * D i ^ (2 * a) * R i ^ c ≤ m i ^ 2 := by
  have hs : (fun i => (2 * a) * Real.log (D i) + c * Real.log (R i)) =o[l]
      (fun i => Real.log (m i)) :=
    (hd.const_mul_left (2 * a)).add ((hr.trans hd).const_mul_left c)
  filter_upwards [tendsto_atTop.1 hm 2, hp, hs.bound zero_lt_one] with i hi hpos hb
  have hm' : 0 < m i := by linarith
  have hl := Real.log_nonneg (show 1 ≤ m i by linarith)
  rcases hpos with ⟨hD, hR⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg hl, one_mul] at hb
  apply (Real.log_le_log_iff
    (show 0 < m i * D i ^ (2 * a) * R i ^ c by positivity)
    (show 0 < m i ^ 2 by positivity)).1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hm'.ne' (by positivity),
    Real.log_rpow hD, Real.log_rpow hR, Real.log_pow]
  norm_num
  linarith [(abs_le.mp hb).2]

-- The same distance works for every fixed c; the eventual threshold may depend on c.
theorem precision_four_tests (m D R dist : ι → ℝ) (a : ℝ)
    (hm : Tendsto m l atTop) (hp : ∀ᶠ i in l, 0 < D i ∧ 0 < R i)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i)))
    (hd : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i)))
    (ht : ∀ᶠ i in l, dist i ≤ (2 : ℝ) ^ (-(m i ^ 4))) :
    (∀ᶠ i in l, dist i ≤ (2 : ℝ) ^ (-(2 * (m i * D i ^ (2 * a))))) ∧
    (∀ c : ℝ, ∀ᶠ i in l, dist i ≤ (2 : ℝ) ^ (-(m i * D i ^ (2 * a) * R i ^ c))) := by
  have h : ∀ c : ℝ, ∀ᶠ i in l, 2 * (m i * D i ^ (2 * a) * R i ^ c) ≤ m i ^ 4 := by
    intro c
    filter_upwards [tendsto_atTop.1 hm 2, precision_growth m D R a c hm hp hr hd]
      with i hi hg
    have hsq : 2 ≤ m i ^ 2 := by nlinarith
    calc
      _ ≤ 2 * m i ^ 2 := by linarith
      _ ≤ m i ^ 2 * m i ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by ring
  constructor
  · filter_upwards [ht, h 0] with i hi hb
    rw [Real.rpow_zero, mul_one] at hb
    exact hi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hb))
  · intro c
    filter_upwards [ht, h c] with i hi hb
    apply hi.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show 0 ≤ m i ^ 4 by positivity]

end Q484.Tensor
