import Q484.Quant.StationWaveCost
namespace Q484.CompareFull
open Q484.Local
set_option maxHeartbeats 1200000
theorem receiveLiftCost {F I : Type} [Field F] [NumberField F] [Fintype I]
    {p : ℕ} {P H L budget cost : ℝ}
    (hp : 1 < p) (hL : 1 ≤ L) (hH : H ≤ L) (ht : ballThreshold F ≤ L)
    (hi : Real.log (Fintype.card I : ℝ) ≤ L) (hP : P ≤ L) (hc : cost ≤ L)
    (hb : (100 + 8*Real.log p)*L ≤ budget*Real.log 2) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    let X := (Fintype.card I : ℝ)*(Real.exp (ballThreshold F)*(p:ℝ)^m/(p:ℝ)^e)^2
    cost + (2*(e:ℝ)*Real.log p + Real.log (max 1 X)) + Real.log 2 ≤ budget*Real.log 2 ∧
    (2:ℝ)^L + X ≤ (2:ℝ)^budget := by
  intro e m X
  have h0 : 0 ≤ L := by linarith
  have wave := Q484.Quant.station_wave_cost (F := F) (I := I) (block:=0) (rawBits:=0)
    (rows:=0) (Hbudget:=L) (A:=L) hp hL (by simpa using h0) le_rfl
    (by simpa using h0) le_rfl hH ht hi hP
  dsimp only at wave
  simp only [Nat.cast_zero, pow_zero, Real.log_one, zero_div, add_zero, zero_add] at wave
  change (L+L)*Real.log 2 + (2*(e:ℝ)*Real.log p + Real.log (max 1 X)) + Real.log 2 ≤ _ at wave
  have lp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.le)
  have le0 : 0 ≤ 2*(e:ℝ)*Real.log p := by positivity
  have lx := Real.log_nonneg (le_max_left 1 X)
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl : L ≤ (L+L)*Real.log 2 := by
    nlinarith [mul_nonneg h0 (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  constructor
  · linarith only [wave, hb, hc, hl]
  have hLa : L ≤ budget-1 := by
    apply (mul_le_mul_iff_left₀ l2).mp
    linarith only [wave,hb,le0,lx,mul_nonneg h0 l2.le]
  have hm : max 1 X ≤ (2:ℝ)^(budget-1) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      ← Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left 1 X))]
    linarith only [wave,hb,le0,hl,h0]
  calc
    _ ≤ (2:ℝ)^(budget-1) + 2^(budget-1) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hLa) ((le_max_right _ _).trans hm)
    _ = 2^budget := by
      have h := Real.rpow_add (by norm_num : (0:ℝ)<2) (budget-1) 1
      rw [sub_add_cancel, Real.rpow_one] at h
      rw [← mul_two, ← h]
#print axioms receiveLiftCost
end Q484.CompareFull
