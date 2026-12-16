import Mathlib

namespace Q484.Scales
open Real

private theorem dyadic_mul {u v x y : ℝ} (hv : 0 ≤ v)
    (hu : u ≤ (2 : ℝ)^x) (hw : v ≤ (2 : ℝ)^y) :
    u*v ≤ (2 : ℝ)^(x+y) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hu hw hv (by positivity)

private theorem dyadic_power {u x : ℝ} (hu : 0 ≤ u) (h : u ≤ (2 : ℝ)^x) (n : ℕ) :
    u^n ≤ (2 : ℝ)^(x*n) := by
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  exact pow_le_pow_left₀ hu h n

private theorem dyadic_quarter {x e z : ℝ} (h : x ≤ (2 : ℝ)^e) (he : e + 2 ≤ -z) :
    x ≤ (2 : ℝ)^(-z) / 4 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have h4 : (4 : ℝ) ≤ (2 : ℝ)^(2 : ℝ) := by norm_num
  exact (dyadic_mul (by norm_num) h h4).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)

theorem upper_error_budget {t q : ℕ} {N V B ε P roundErr U F W : ℝ}
    (hN : 0 ≤ N) (hV : 0 ≤ V) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (hn : N ≤ (2 : ℝ)^F) (hv : V ≤ (2 : ℝ)^(U+1))
    (hb : B ≤ (2 : ℝ)^W) (ht : (t : ℝ) ≤ (2 : ℝ)^(t : ℝ))
    (hε : ε ≤ (2 : ℝ)^(U - U^400)) (hr : roundErr ≤ (2 : ℝ)^(-(U^380)))
    (h₁ : (t : ℝ) + (U+1)*((t-1 : ℕ) : ℝ) + (U - U^400) + 2 ≤ -(U^350))
    (h₂ : F + (-(q : ℝ) + W*t) + 2 ≤ -(U^350))
    (h₃ : F + (P/3 + ((t : ℝ) + W*((t-1 : ℕ) : ℝ) + -P)) + 2 ≤ -(U^350))
    (h₄ : -(U^380) + 2 ≤ -(U^350)) :
    (t : ℝ) * V^(t-1) * ε + N * ((2 : ℝ)^(-(q : ℝ)) * B^t +
      (2 : ℝ)^(P/3) * ((t : ℝ) * B^(t-1) * (2 : ℝ)^(-P))) +
      roundErr ≤ (2 : ℝ)^(-(U^350)) := by
  have hδ := dyadic_quarter (dyadic_mul he
    (dyadic_mul (by positivity) ht (dyadic_power hV hv (t-1))) hε) h₁
  have hq := dyadic_quarter (dyadic_mul (by positivity) hn
    (dyadic_mul (by positivity) (le_refl ((2 : ℝ)^(-(q : ℝ)))) (dyadic_power hB hb t))) h₂
  have hp := dyadic_quarter (dyadic_mul (by positivity) hn
    (dyadic_mul (by positivity) (le_refl ((2 : ℝ)^(P/3)))
      (dyadic_mul (by positivity) (dyadic_mul (by positivity) ht
        (dyadic_power hB hb (t-1))) (le_refl ((2 : ℝ)^(-P)))))) h₃
  rw [mul_add N]
  linarith only [hδ, hq, hp, dyadic_quarter hr h₄]

end Q484.Scales
