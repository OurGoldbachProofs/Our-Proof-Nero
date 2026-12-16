import Q484.PositiveSection.LetterWindowPower

namespace Q484.PositiveSection
open Q484.AddChange Q484.Scales Q484.Division Q484.Local Filter Module

set_option maxHeartbeats 1800000 in
theorem letterScaleFactsPower (j d k w a b n m₀ u e C d₀ t z : ℕ)
    (hC : j+1 ≤ C) (hd : d₀+2 ≤ C) (ht : 2 ≤ t)
    {H M₁ A F : ℝ} (hH : 0 ≤ H) (hM : 1 ≤ M₁) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (Z f : ℝ) (v : ℕ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let N := m ^ e
    let J := m * ⌈R⌉₊^j
    ∀ (aux : ℕ),
    let M := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let D := d * (M+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let B := Real.exp (A*M)
    let δ := F*precision 0 m aux
    let r := 1/R^u
    let Hrow := letterCost bits D a b J n k m₀ B δ r M₁
      (H*(1+Real.log N)+Real.log N) (H*(1+Real.log N))
    let X := v*Real.log N
    let aMax := (letterArchCost D J bits n k m₀ B δ r M₁ + ((D:ℝ)+J*m₀)*X)/Real.log 2
    let Hbudget := 2 * letterCost bits D a b J n k m₀ B δ r M₁ (R^t) (R^t) / Real.log 2
    1 ≤ m ∧ 4 ≤ R ∧ 0 < r ∧ r ≤ 1 ∧ 0 ≤ Hrow ∧
    f ≤ R^t ∧ 0 ≤ X ∧ X ≤ R^t ∧ (N:ℝ)^v ≤ 2*Real.exp X ∧
    0 ≤ aMax ∧ aMax ≤ (m:ℝ)*R^(C+t+101) ∧
    (⌈(m:ℝ)*R^(C+100)⌉₊:ℝ) ≤ (m:ℝ)*R^(C+t+101) ∧
    Hbudget ≤ (m:ℝ)*R^(C+t+101) ∧
    ∀ (L : Type) [Field L] [NumberField L] (T : ℕ),
      (finrank ℚ L : ℝ) + rootDiscr L ≤ Z * (m:ℝ)^z → (T:ℝ) ≤ 4 * R^62 →
      ballThreshold L + T*Hrow ≤ (⌈(m:ℝ)*R^(C+100)⌉₊:ℝ) * Real.log 2 := by
  filter_upwards [letterTerminalPower j d k w a b n m₀ u e C d₀ z hC hd hH hM hA hF Z,
    letterWindowPower j d k w a b n m₀ u C d₀ t hC hd hM hA hF, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 4),
    smooth_top.eventually (eventually_ge_atTop ((v:ℝ)*e)), letterLogSmooth,
    smooth_top.eventually (eventually_ge_atTop f)] with m hterm hwin hm hr hv hl hf
  intro R N J aux M D bits B δ r Hrow X aMax Hbudget
  change 4 ≤ R at hr
  change (v:ℝ)*e ≤ R at hv
  change f ≤ R at hf
  have hR : 1 ≤ R := by linarith
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from pow_pos (show 0 < m from hm) e))
  have hcost : 0 ≤ Hrow := by
    have hfin := add_nonneg (mul_nonneg hH (add_nonneg zero_le_one hN)) hN
    have ha := mul_nonneg hH (add_nonneg zero_le_one hN)
    have hlow := letterArchCost_le_letterCost bits D a b J n k m₀ B δ r M₁ _ _ 0 hfin ha
    rw [mul_zero, add_zero] at hlow
    exact (letterArchCost_nonneg D J bits n k m₀ B δ r M₁ hB hr₀ hr₁ hM).trans hlow
  have hx : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) hN
  have hxr : X ≤ R^t := by
    refine le_trans ?_ (pow_le_pow_right₀ hR ht)
    rw [sq]
    unfold X N
    rw [Nat.cast_pow, Real.log_pow, ← mul_assoc]
    exact mul_le_mul hv hl (Real.log_nonneg (by exact_mod_cast hm)) (zero_le_one.trans hR)
  have hv' : (N:ℝ)^v ≤ 2*Real.exp X := by
    unfold X
    rw [← Real.log_pow, Real.exp_log (pow_pos (show 0 < (N:ℝ) by unfold N; have hm' : 0 < m := hm; positivity) v)]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hwin aux (R^t) (R^t) X (by positivity) hx hxr le_rfl le_rfl
  exact ⟨hm,hr,hr₀,hr₁,hcost,hf.trans (le_self_pow₀ hR (by omega)),hx,hxr,hv',
    h₁,h₂,h₃,h₄,(hterm aux).2⟩

end Q484.PositiveSection



