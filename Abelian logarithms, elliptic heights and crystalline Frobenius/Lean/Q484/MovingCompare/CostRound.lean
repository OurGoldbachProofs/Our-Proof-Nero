import Mathlib

namespace Q484.MovingCompare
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


set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem round_loss {s t a k b : ℕ} {U prec D precision amp R C : ℝ}
    {terms chain states E X Y Z : ℝ}
    (hr : 0 ≤ R) (hc : 0 ≤ C) (hs : 0 ≤ states) (hn : 0 ≤ terms)
    (hb : terms ≤ (2 : ℝ)^D) (hR : R ≤ (2 : ℝ)^X)
    (hchain0 : 0 ≤ chain) (hchain : Real.sqrt chain ≤ (2 : ℝ)^E)
    (hY : 2*((a+k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^Y)
    (hZ : states * C ≤ (2 : ℝ)^Z)
    (hp : D + precision / 3 + amp + U^380 + 2 ≤ prec)
    (ha : D + X*t + U^380 + 2 ≤ a)
    (hd : E + D + Y + Z*((s+2 : ℕ) : ℝ)*t + U^380 + 1 ≤ b) :
    (2 : ℝ) ^ (-prec + D + (precision / 3) + amp) + terms * (1/2^a) * R ^ t +
      Real.sqrt (chain * (terms * ((2*((a+k+1 : ℕ) : ℝ)) *
          (((states * C) ^ (s + 2)) ^ t))) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ (2 : ℝ)^(-(U^380)) := by
  have h₁ := dyadic_quarter
    (le_refl ((2 : ℝ)^(-prec + D + precision / 3 + amp)))
    (show -prec + D + precision / 3 + amp + 2 ≤ -(U^380) by linarith only [hp])
  have hi (n : ℕ) : 1 / (2 : ℝ)^n ≤ (2 : ℝ)^(-(n : ℝ)) := by
    simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, le_refl]
  have h₂ := dyadic_quarter (dyadic_mul (pow_nonneg hr t)
    (dyadic_mul (by positivity) hb (hi a)) (dyadic_power hr hR t))
    (show D + -(a : ℝ) + X*t + 2 ≤ -(U^380) by linarith only [ha])
  have hpow := dyadic_power (pow_nonneg (mul_nonneg hs hc) (s+2))
    (dyadic_power (mul_nonneg hs hc) hZ (s+2)) t
  have hprod := dyadic_mul (by positivity) hb (dyadic_mul (by positivity) hY hpow)
  have h₃ := dyadic_quarter (dyadic_mul (by positivity)
    (dyadic_mul (by positivity) hchain hprod) (hi (b+1)))
    (show E + (D + (Y + Z*((s+2 : ℕ) : ℝ)*t)) + -((b+1 : ℕ) : ℝ) + 2 ≤ -(U^380) by
      rw [Nat.cast_add b 1, Nat.cast_one]; linarith only [hd])
  rw [show chain * (terms * ((2*((a+k+1 : ℕ) : ℝ)) *
          (((states * C) ^ (s + 2)) ^ t))) ^ 2 / (2 ^ (b+1)) ^ 2 =
      chain * ((terms * ((2*((a+k+1 : ℕ) : ℝ)) *
          (((states * C) ^ (s + 2)) ^ t))) / (2 ^ (b+1))) ^ 2 by rw [div_pow, mul_div_assoc],
      Real.sqrt_mul hchain0, Real.sqrt_sq (by positivity)]
  conv_lhs => rhs; rw [← mul_div_assoc, div_eq_mul_one_div]
  linarith only [h₁,h₂,h₃, show 0 ≤ (2 : ℝ)^(-(U^380)) by positivity]

theorem round_tail_budget {s t b : ℕ} {U E D Y Z : ℝ}
    (hu : 8 ≤ U) (hs : ((s+2 : ℕ) : ℝ) ≤ U^2) (ht : (t : ℝ) ≤ U^100)
    (he : E ≤ U^200) (hd : D ≤ U^200) (hy : Y ≤ U^200) (hz : Z ≤ U^200)
    (hb : 2*U^380 ≤ (b : ℝ)) :
    E + D + Y + Z*((s+2 : ℕ) : ℝ)*t + U^380 + 1 ≤ b := by
  have h1 : 1 ≤ U := by linarith
  have h0 : 0 ≤ U := zero_le_one.trans h1
  have hprod : Z*((s+2 : ℕ) : ℝ)*t ≤ U^302 := by
    have h := mul_le_mul (mul_le_mul hz hs (Nat.cast_nonneg _) (by positivity))
      ht (Nat.cast_nonneg _) (by positivity)
    rw [← pow_add, ← pow_add] at h
    exact h
  have hpow : 8 * U^302 ≤ U^380 := by
    refine (mul_le_mul_of_nonneg_right hu (pow_nonneg h0 302)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  linarith only [hprod,hpow,he,hd,hy,hb,one_le_pow₀ h1 (n := 302),
    pow_le_pow_right₀ h1 (by decide : 200 ≤ 302)]

end Q484.MovingCompare
