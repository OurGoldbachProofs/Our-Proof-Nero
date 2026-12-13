import LebNearPhaseWeight
open MeasureTheory
noncomputable section
namespace Leb

def phaseIntegrand (G : ℝ → ℝ → ℂ) (t s : ℝ) : ℂ :=
  (((1-s^2)/s^2 : ℝ) : ℂ) * ((G t s + G t (-s))/2-1)

theorem phaseIntegrand_bound {n : ℕ} (hn : 1 ≤ Real.log n) {B : ℝ} (hb : 0 ≤ B)
    {G : ℝ → ℝ → ℂ}
    (hd : ∀ t s : ℝ, |s| < 1 → DifferentiableAt ℝ (fun v => G v s) t)
    (hsml : ∀ t s : ℝ, 0 < s → s ≤ 1/2 →
      ‖deriv (fun v => G v s) t + deriv (fun v => G v (-s)) t‖ ≤ B * Real.log n * s^2)
    (hbig : ∀ t s : ℝ, 1/2 < |s| → |s| < 1 →
      ‖deriv (fun v => G v s) t‖ ≤ B * phaseMajorant n |s| / (1-|s|))
    : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ v, ∃ d : ℂ,
      HasDerivAt (fun w => phaseIntegrand G w s) d v ∧
      ‖d‖ ≤ 8 * B * phaseMajorant n s := by
    intro s hs v
    obtain ⟨hp,hl⟩ := hs
    have pos := abs_of_pos hp
    have dh := (hd v s (by rwa [pos])).hasDerivAt
    have dk := (hd v (-s) (by rwa [abs_neg,pos])).hasDerivAt
    refine ⟨_, (((dh.add dk).div_const (2:ℂ)).sub_const 1).const_mul
      (((1-s^2)/s^2 : ℝ) : ℂ), ?_⟩
    have hsq : 0 < s^2 := by positivity
    have hm : 0 ≤ 1-s^2 := by nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm hsq.le),
      norm_div, Complex.norm_ofNat]
    have major := phaseMajorant_ge_log n ⟨hp,hl⟩
    have bm : 0 ≤ B * phaseMajorant n s := mul_nonneg hb (by linarith)
    rcases le_or_gt s (1/2) with hs | hs
    · apply le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hsml v s hp hs) (by norm_num : (0:ℝ) ≤ 2))
          (div_nonneg hm hsq.le))
      rw [div_mul_eq_mul_div, div_le_iff₀ hsq]
      calc
        _ ≤ 1 * (B * Real.log n * s^2 / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by have hlog := zero_le_one.trans hn; positivity)
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left major hb) hsq.le
          nlinarith [mul_nonneg bm hsq.le]
    · have h1 := hbig v s (by rwa [pos]) (by rwa [pos])
      have h2 := hbig v (-s) (by rwa [abs_neg,pos]) (by rwa [abs_neg,pos])
      rw [pos] at h1
      rw [abs_neg,pos] at h2
      have hh := (norm_add_le _ _).trans (add_le_add h1 h2)
      refine le_trans (mul_le_mul_of_nonneg_left
        (show ‖deriv (fun w => G w s) v + deriv (fun w => G w (-s)) v‖ / 2 ≤ B * phaseMajorant n s / (1-s) from by linarith [hh])
        (div_nonneg hm hsq.le)) ?_
      have he : 1-s^2 = (1+s)*(1-s) := by ring
      rw [he]
      calc
        _ = (1+s) * (B * phaseMajorant n s) / s^2 := by
          have : 0 < 1-s := by linarith
          field_simp
        _ ≤ _ := by
          apply (div_le_iff₀ hsq).mpr
          nlinarith [mul_le_mul_of_nonneg_right (show 1+s ≤ 8*s^2 by nlinarith) bm]

theorem phaseIntegral_lipschitz {n : ℕ} (hn : 1 ≤ Real.log n) {B : ℝ} (hb : 0 ≤ B)
    {G : ℝ → ℝ → ℂ}
    (hd : ∀ t s : ℝ, |s| < 1 → DifferentiableAt ℝ (fun v => G v s) t)
    (hsml : ∀ t s : ℝ, 0 < s → s ≤ 1/2 →
      ‖deriv (fun v => G v s) t + deriv (fun v => G v (-s)) t‖ ≤ B * Real.log n * s^2)
    (hbig : ∀ t s : ℝ, 1/2 < |s| → |s| < 1 →
      ‖deriv (fun v => G v s) t‖ ≤ B * phaseMajorant n |s| / (1-|s|))
    (hint : ∀ t, IntervalIntegrable (phaseIntegrand G t) volume 0 1)
    (t u : ℝ) :
    |((1/2:ℂ) * ∫ s in (0:ℝ)..1, phaseIntegrand G t s).im -
      ((1/2:ℂ) * ∫ s in (0:ℝ)..1, phaseIntegrand G u s).im| ≤
      16 * B * Real.log n * |t-u| := by
  have bound := phaseIntegrand_bound hn hb hd hsml hbig
  rw [← Complex.sub_im, ← mul_sub]
  apply le_trans (Complex.abs_im_le_norm _)
  rw [norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (phaseMajorant_lipschitz hn (by positivity : 0 ≤ 8 * B) hint bound t u) (norm_nonneg _))
  rw [norm_div, norm_one, Complex.norm_ofNat]
  have : 0 ≤ Real.log n := by linarith
  nlinarith [show 0 ≤ B * Real.log n * |t-u| by positivity]

#print axioms phaseIntegral_lipschitz
end Leb
