import Q484.PositiveSection.LetterBitsUpper

namespace Q484.ReceivingFull
open Real Q484.PositiveSection

private theorem tower_log_add {x y s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hy : y ≤ s) :
    log (max 1 (exp x * exp y + 2)) ≤ x + s + 2 := by
  apply (log_le_iff_le_exp (by positivity : 0 < max 1 (exp x * exp y + 2))).mpr
  have he := one_le_exp (add_nonneg hx hs)
  rw [Real.exp_add (x + s) 2, ← Real.exp_add x y]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 2) (exp_pos (x+s)).le
  have hxy : exp (x+y) ≤ exp (x+s) := exp_le_exp.mpr (add_le_add le_rfl hy)
  exact max_le (by linarith only [he, hh]) (by linarith only [he, hh, hxy])

set_option maxHeartbeats 1600000 in
theorem tower_candidate_bounds (d v w M J : ℕ) (A radius δ r R S P : ℝ)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hd1 : δ ≤ 1) (hr : r ≤ S)
    (hR : 100 ≤ R) (hS : 1 ≤ S) (hM : (M : ℝ) ≤ S) (hJ : (J : ℝ) ≤ S)
    (hd : (d : ℝ) ≤ R) (hv : (v : ℝ) ≤ R)
    (hw : (d : ℝ) * (v + 3 * w) + 3 ≤ R)
    (ha : A ≤ R) (hu : log (max 1 radius) ≤ R) (hl : log (1/δ) ≤ R)
    (hP : 100 * (S * R^2) ≤ P) :
    let deg := d * (M+1)
    let bits := deg * (v + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let Hq := (bits : ℝ) * log 2 + log (max 1 (exp (A*M) * exp r + 2))
    (bits : ℝ) ≤ P ∧ (J : ℝ) ≤ P ∧ (deg : ℝ) ≤ P ∧ Hq ≤ P ∧
    (bits : ℝ)*log 2 + deg*log (max 1 radius) + J*log (1/δ) ≤ 2*P*log 2 ∧
    (v : ℝ)*log ((deg : ℝ)+1) + Hq ≤ P*log 2 := by
  intro deg bits Hq
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hs₁ : S ≤ S * R := le_mul_of_one_le_right hS₀ hR₁
  have hs₂ : S * R ≤ S * R^2 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hR₁ (by decide : 1 ≤ (2:ℕ))) hS₀
  have hM' : (M : ℝ) + 1 ≤ 2*S := by linarith
  have hdeg : (deg : ℝ) ≤ R * (2*S) := by
    simp only [deg, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul hd hM' (by positivity) hR₀
  have hb : (bits : ℝ) ≤ R * (2*S) * R :=
    (letterBitsLinear d v w M hR₁).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hw hM' (by positivity) hR₀) hR₀)
  have ht : 1/2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have ht' : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hbits := (mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) bits) ht').trans hb
  have hq : Hq ≤ R * (2*S) * R + (R*S + S + 2) :=
    add_le_add hbits ((tower_log_add (mul_nonneg hA (Nat.cast_nonneg _)) hS₀ hr).trans
      (add_le_add (add_le_add (mul_le_mul ha hM (Nat.cast_nonneg _) hR₀) le_rfl) le_rfl))
  have hp₀ : 0 ≤ P := (by positivity : 0 ≤ 100 * (S * R^2)).trans hP
  have hp₂ := mul_le_mul_of_nonneg_left ht hp₀
  have hu' := mul_le_mul hdeg hu (log_nonneg (le_max_left _ _)) (by positivity)
  have hl' := mul_le_mul hJ hl (log_nonneg ((one_le_div hδ).mpr hd1)) hS₀
  have hlog : log ((deg : ℝ)+1) ≤ R*(2*S) :=
    (Real.log_le_sub_one_of_pos (by positivity : 0 < (deg:ℝ)+1)).trans (by simpa using hdeg)
  have hv' := mul_le_mul hv hlog (log_nonneg (by simp)) hR₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hb, hJ, hdeg, hq, hbits, hu', hl', hv', hS, hs₁, hs₂, hP, hp₂]

end Q484.ReceivingFull
