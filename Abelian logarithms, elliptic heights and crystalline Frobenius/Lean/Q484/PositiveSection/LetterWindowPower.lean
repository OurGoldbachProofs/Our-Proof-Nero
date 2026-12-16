import Q484.PositiveSection.LetterCostEnlarge
import Q484.PositiveSection.LetterGoodArchCost
import Q484.PositiveSection.LetterTerminalPower

namespace Q484.PositiveSection
open Q484.AddChange Q484.Scales Filter

set_option maxHeartbeats 1100000 in
theorem letterWindowPower (j d k w a b n m₀ u C d₀ t : ℕ) (hC : j+1 ≤ C) (hd : d₀+2 ≤ C)
    {M₁ A F : ℝ} (hM : 1 ≤ M₁) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let J := m * ⌈R⌉₊^j
    ∀ (aux : ℕ) (Hf Ha X : ℝ), 0 ≤ Hf → 0 ≤ X → X ≤ Ha → Hf ≤ R^t → Ha ≤ R^t →
    let M := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let D := d * (M+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let B := Real.exp (A*M)
    let δ := F*precision 0 m aux
    let r := 1/R^u
    let aMax := (letterArchCost D J bits n k m₀ B δ r M₁ + ((D:ℝ)+J*m₀)*X)/Real.log 2
    let Hbudget := 2 * letterCost bits D a b J n k m₀ B δ r M₁ Hf Ha / Real.log 2
    0 ≤ aMax ∧ aMax ≤ (m:ℝ)*R^(C+t+101) ∧
    (⌈(m:ℝ)*R^(C+100)⌉₊:ℝ) ≤ (m:ℝ)*R^(C+t+101) ∧
    Hbudget ≤ (m:ℝ)*R^(C+t+101) := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [letterTerminalPower j d k w a b n m₀ u 0 C d₀ 0 hC hd
    (zero_le_one : (0:ℝ) ≤ 1) hM hA hF 1, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 2),
    smooth_top.eventually (eventually_ge_atTop (2 / Real.log 2))] with m hu hm hr ht
  intro R J aux Hf Ha X h₀ hx hxa hf ha M D bits B δ r aMax Hbudget
  change 2 ≤ R at hr
  change 2 / Real.log 2 ≤ R at ht
  have hR : 1 ≤ R := by linarith
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hcost : letterCost bits D a b J n k m₀ B δ r M₁ 1 1 ≤ (m:ℝ)*R^(C+4) := by
    simpa only [pow_zero, Nat.cast_one, Real.log_one, add_zero, mul_one] using (hu aux).1
  have hmain := (letterCostEnlarge bits D a b J n k m₀ B δ r M₁ Hf Ha (R^t)
    hB hr₀ hr₁ hM (one_le_pow₀ hR) hf ha).trans
      (mul_le_mul_of_nonneg_left hcost (by positivity))
  have hpos : 0 ≤ aMax := div_nonneg (add_nonneg
    (letterArchCost_nonneg D J bits n k m₀ B δ r M₁ hB hr₀ hr₁ hM)
      (mul_nonneg (by positivity) hx)) h₂.le
  have hle : aMax ≤ Hbudget := by
    have h' := letterArchCost_le_letterCost bits D a b J n k m₀ B δ r M₁ Hf Ha X h₀ hxa
    have h'' := div_le_div_of_nonneg_right h' h₂.le
    unfold Hbudget
    rw [mul_div_assoc]
    change aMax ≤ _ at h''
    linarith only [hpos,h'']
  have hbud : Hbudget ≤ (m:ℝ)*R^(C+t+101) := by
    calc
      Hbudget = 2 / Real.log 2 * letterCost bits D a b J n k m₀ B δ r M₁ Hf Ha := by
        unfold Hbudget; ring
      _ ≤ 2 / Real.log 2 * (R^t * ((m:ℝ)*R^(C+4))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ R * (R^t * ((m:ℝ)*R^(C+4))) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (m:ℝ)*R^(C+t+5) := by
        rw [show C+t+5 = C+4+t+1 by omega, pow_succ R (C+4+t), pow_add R (C+4) t]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)
  exact ⟨hpos, hle.trans hbud, letterCeil hm hr _ _ (by omega), hbud⟩

end Q484.PositiveSection

