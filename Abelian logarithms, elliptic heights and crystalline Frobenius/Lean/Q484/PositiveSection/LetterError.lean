import Q484.Readout.CharacterBudget
import Q484.PositiveSection.LetterBzero

namespace Q484.PositiveSection

theorem letterError (J M t D k b : ℕ) (δ : ℂ) (W mass B η x y z : ℝ)
    (hs : 8 * (2 + (4*t+1)*(J+3)) ≤ M)
    (hj : (J : ℝ) ≤ 2 ^ t) (hb : 0 ≤ B * η⁻¹) (hb' : B * η⁻¹ ≤ 2 ^ (4*t))
    (hx : x ≤ (t:ℝ)/2) (hy : y ≤ (t:ℝ)/2) (hz : z ≤ (t:ℝ)/2)
    (hr : mass * W ≤ (t:ℝ)/2) (hd : ‖δ‖ * W ≤ (t:ℝ)/2)
    (hw : ((D : ℝ)+1)^k * W^D ≤ 2^b) :
    let T := Real.exp x + B * η⁻¹ * (1/2 : ℝ)^M
    let H := (J:ℝ) * (B * η⁻¹) * T ^ J * Real.exp (mass * W) + 2 * Real.exp y ^ J
    8 * (mass * W) ≤ (M : ℝ) ∧ 8 * (‖δ‖ * W) ≤ (M : ℝ) ∧
    2 / (2:ℝ)^(b+1+M/2+1) * (((D:ℝ)+1)^k * W^D) +
      (H * Real.exp (‖δ‖ * W) + 2 * Real.exp z) * (1/2:ℝ)^M ≤ (1/2:ℝ)^(M/2) := by
  intro T H
  let s := 2 + (4*t+1)*(J+3)
  have hts : t ≤ s := by unfold s; nlinarith
  have hts' : (t:ℝ)/2 ≤ (s:ℝ) := by
    have : (t:ℝ) ≤ s := by exact_mod_cast hts
    linarith
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have ht := pow_le_pow_right₀ h2 (show t ≤ 4*t by omega)
  have hu := pow_le_pow_right₀ h2 (show 4*t ≤ 4*t+1 by omega)
  have ht' := ht.trans hu
  have hT : T ≤ (2:ℝ)^(4*t+1) := by
    have hv := mul_le_of_le_one_right hb (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (n := M))
    unfold T
    rw [pow_succ]
    linarith [(exp_le_pow_half t hx).trans ht]
  have hH : H ≤ (2:ℝ)^s := by
    have hT0 : 0 ≤ T := add_nonneg (Real.exp_pos _).le (mul_nonneg hb (by positivity))
    refine (Readout.fwCharacterCost J (one_le_pow₀ h2) (hj.trans ht') hb (hb'.trans hu)
      hT0 hT ((exp_le_pow_half t hr).trans ht') (Real.exp_pos y).le
      ((exp_le_pow_half t hy).trans ht')).trans ?_
    unfold s
    rw [pow_add (2:ℝ) 2 ((4*t+1)*(J+3)), pow_mul (2:ℝ) (4*t+1) (J+3)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsm : 8 * s ≤ M := hs
  have hs2 : 2 ≤ s := Nat.le_add_right _ _
  refine ⟨(mul_le_mul_of_nonneg_left (hr.trans hts') (by norm_num : (0:ℝ) ≤ 8)).trans
    (by exact_mod_cast hsm), ?_⟩
  exact Readout.characterBudget δ W H (Real.exp z) D k M _ s b (M/2)
    (hd.trans hts') hsm hH ((exp_le_pow_half t hz).trans (pow_le_pow_right₀ h2 hts))
    ((exp_le_pow_half t hd).trans (pow_le_pow_right₀ h2 hts)) (by omega) hw le_rfl

end Q484.PositiveSection

