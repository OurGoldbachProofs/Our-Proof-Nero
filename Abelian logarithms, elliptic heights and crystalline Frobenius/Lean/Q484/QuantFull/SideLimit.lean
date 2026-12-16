import Q484.Quant.LayerParameters
import Q484.Quant.StageMonotone
import Q484.Quant.StagePaper

namespace Q484.Quant
open Filter Topology Q484.Main

theorem side_limit {D y row h : ℕ → ℝ} {A u q L : ℝ} (C₁ C₂ : ℝ)
    (hA : 1 ≤ A) (hu : 0 ≤ u) (hsize : 4*u ≤ A*(Real.log 2/40))
    (hq : 0 ≤ q) (hL : q < L)
    (hd : Tendsto D atTop atTop) (hy : Tendsto y atTop atTop)
    (hr : Tendsto (fun n => row n / Real.log (D n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => Real.log (D n) / y n) atTop (𝓝 0))
    (hh : ∀ᶠ n in atTop, A * h n ≤ y n) :
    ∀ᶠ n in atTop,
      q * Real.log (⌈D n⌉₊ : ℝ) + u*C₁*(1+row n) ≤ L * Real.log (D n) ∧
      q * Real.log (⌈D n⌉₊ : ℝ) + u*(C₂*(1+row n) + h n) ≤ (Real.log 2/40)*y n := by
  have first (C : ℝ) : ∀ᶠ n in atTop,
      q * Real.log (⌈D n⌉₊ : ℝ) + u*C*(1+row n) ≤ L * Real.log (D n) := by
    have gap : 0 < (L-q)/2 := by linarith
    have small := hr.const_mul (u*C)
    rw [mul_zero] at small
    filter_upwards [hd.eventually (eventually_gt_atTop 1),
      (Real.tendsto_log_atTop.comp hd).eventually
        (eventually_ge_atTop ((q*Real.log 2+u*C)/((L-q)/2))),
      small.eventually (gt_mem_nhds gap)] with n hn hconst hrow
    have hp := zero_lt_one.trans hn
    have hc : (⌈D n⌉₊ : ℝ) ≤ 2 * D n :=
      (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)
    have hceil := Real.log_le_log (hp.trans_le (Nat.le_ceil (D n))) hc
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hceil
    change u*C*(row n / Real.log (D n)) < (L-q)/2 at hrow
    rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos hn)] at hrow
    have hcst := (div_le_iff₀ gap).mp hconst
    simp only [Function.comp_apply] at hcst
    linarith only [hcst, hrow, mul_le_mul_of_nonneg_left hceil hq]
  have hp : 0 < Real.log 2 / 40 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hsmall := hs.const_mul L
  rw [mul_zero] at hsmall
  filter_upwards [first C₁, first C₂, hh, hy.eventually (eventually_gt_atTop 0),
    hsmall.eventually (gt_mem_nhds (half_pos hp))] with n h₁ h₂ hn hy' hb
  refine ⟨h₁, ?_⟩
  change L * (Real.log (D n) / y n) < (Real.log 2/40)/2 at hb
  rw [← mul_div_assoc, div_lt_iff₀ hy'] at hb
  have hcost : u * h n ≤ (Real.log 2/40)/4 * y n := by
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hA)).mp
    linarith only [mul_le_mul_of_nonneg_left hn hu, mul_le_mul_of_nonneg_right hsize hy'.le]
  linarith only [h₂, hb, hcost, mul_pos hp hy']

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {d u : ℕ} {E : ℝ} {z : ι → K}

theorem QuantitativeInput.layer_side_limit (x : QuantitativeInput d u E z)
    (hd : 0 < d) (v : ℕ) {A β L q q₂ : ℝ} (C₁ C₂ : ℝ) (hA : 1 ≤ A)
    (hsize : 4*(v:ℝ) ≤ A*(Real.log 2/40)) (hq : 0 ≤ q) (hL : q < L) (hq₂ : 0 ≤ q₂)
    (hβ : 0 < β) (hβ' : β < 1) (j : ℕ) (hj : j < u)
    (hr : Tendsto (fun n => (x.rowBits A 4 n j : ℝ) /
      Real.log (stageD β L (x.powerStage A n j))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      let y := x.powerStage A n j
      let D := stageD β L y
      let row := (x.rowBits A 4 n j : ℝ)
      q * Real.log (⌈D⌉₊ : ℝ) + (v:ℝ)*C₁*(1+row) ≤ L * Real.log D ∧
      q₂ * Real.log (⌈D⌉₊ : ℝ) + (v:ℝ)*(C₂*(1+row) + Real.log (coeffHeight (x.f n))) ≤
        (Real.log 2/40)*y := by
  have hy := x.powerStage_tendsto (zero_lt_one.trans_le hA) hj
  have hu := Nat.zero_lt_of_lt hj
  have hh : ∀ᶠ n in atTop, A * Real.log (coeffHeight (x.f n)) ≤ x.powerStage A n j := by
    filter_upwards [x.powerStage_monotone hd hu hA] with n hn
    simpa only [powerStage] using hn.1 (show 0 ∈ Set.Iio u from hu) (show j ∈ Set.Iio u from hj) (Nat.zero_le j)
  have run := fun {t R : ℝ} (ht : 0 ≤ t) (hR : t < R) =>
    side_limit (D := fun n => stageD β L (x.powerStage A n j))
      (y := fun n => x.powerStage A n j) (row := fun n => (x.rowBits A 4 n j : ℝ))
      (h := fun n => Real.log (coeffHeight (x.f n))) C₁ C₂ hA (Nat.cast_nonneg v) hsize ht hR
      ((stageD_top hβ (hq.trans_lt hL)).comp hy) hy hr
      ((log_stageD_sublinear hβ hβ' L).comp hy) hh
  filter_upwards [run hq hL, run hq₂ (show q₂ < q₂+1 by linarith)] with n h₁ h₂
  exact ⟨h₁.1,h₂.2⟩

#print axioms QuantitativeInput.layer_side_limit
end Q484.Quant


