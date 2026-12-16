import Mathlib

namespace Q484.Scales

theorem word_paths {x y z cap err : ℝ} {a b p n t : ℕ}
    (hx : 4 ≤ x) (hc : 0 ≤ cap)
    (hcap : cap ≤ (2:ℝ)^(((n+1:ℕ):ℝ)*(30*x)))
    (ha : (a:ℝ) ≤ 2^x) (hb : (b:ℝ) ≤ 2^x)
    (hp : (p:ℝ) ≤ 2^x) (ht : (t:ℝ) ≤ 2^x)
    (he : 0 ≤ err) (herr : err ≤ (2:ℝ)^(-z))
    (hy : 40*x*((n+1:ℕ):ℝ)*((t+1:ℕ):ℝ) ≤ y) :
    (a:ℝ)*(Real.sqrt (p:ℝ)*cap^t) ≤ (2:ℝ)^y ∧
    (b:ℝ)*(Real.sqrt (p:ℝ)*((t:ℝ)*err*(cap+1)^t)) ≤ (2:ℝ)^(-z + 2*y) := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 1 ≤ (2:ℝ)^x := Real.one_le_rpow (by norm_num) hx₀
  have hs : Real.sqrt (p:ℝ) ≤ (2:ℝ)^x := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, hp.trans (by nlinarith only [hx₁])⟩
  push_cast at hy hcap
  have hc₁ : cap + 1 ≤ (2:ℝ)^(((n:ℝ)+1)*(30*x)+1) := by
    have h : 1 ≤ (2:ℝ)^(((n:ℝ)+1)*(30*x)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    rw [Real.rpow_add h₂, Real.rpow_one]
    linarith only [hcap,h]
  have hpow : (cap+1)^t ≤ (2:ℝ)^((((n:ℝ)+1)*(30*x)+1)*(t:ℝ)) := by
    rw [Real.rpow_mul_natCast h₂.le]
    exact pow_le_pow_left₀ (by positivity) hc₁ t
  have hsum : 3*x + (((n:ℝ)+1)*(30*x)+1)*(t:ℝ) ≤ y := by
    have hn : 0 ≤ x * (n:ℝ) := by positivity
    have hnt : 0 ≤ x * (n:ℝ) * (t:ℝ) := by positivity
    have ht₁ : 0 ≤ (x-1)*(t:ℝ) :=
      mul_nonneg (by linarith) (by positivity)
    have ht₀ : 0 ≤ (t:ℝ) := by positivity
    linarith only [hy,hn,hnt,ht₁,ht₀,hx₀]
  constructor
  · calc
      _ ≤ (2:ℝ)^x * (2^x * 2^((((n:ℝ)+1)*(30*x)+1)*(t:ℝ))) := by
        have hct : cap^t ≤ (cap+1)^t := pow_le_pow_left₀ hc (by linarith) t
        have hct' := hct.trans hpow
        gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_add h₂]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith only [hsum,hx₀]
  · calc
      _ ≤ (2:ℝ)^x * (2^x * (2^x * 2^(-z) *
          2^((((n:ℝ)+1)*(30*x)+1)*(t:ℝ)))) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_add h₂]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hy₀ : 0 ≤ y := le_trans (by positivity) hy
        linarith only [hsum,hy₀]

end Q484.Scales
