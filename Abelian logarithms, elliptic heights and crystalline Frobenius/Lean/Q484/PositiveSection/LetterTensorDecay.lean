import Q484.Scales.LogScale

namespace Q484.PositiveSection
open Filter Q484.Scales

private theorem decayOfBudget {t M : ℕ} {w B : ℝ}
    (hB : 1 ≤ B) (hb : B+1 ≤ (2:ℝ)^w) (hw : 1 ≤ w)
    (hc : 2*w*t ≤ (M:ℝ)/16) :
    let ε := (1/2:ℝ)^(M/4)
    (t:ℝ)*ε*(B+ε)^(t-1) ≤ (1/2:ℝ)^(M/8) := by
  have hp : (0:ℝ) < 2 := by norm_num
  have hh (x : ℝ) : (1/2:ℝ)^x = (2:ℝ)^(-x) := by
    rw [one_div, Real.inv_rpow hp.le, Real.rpow_neg hp.le]
  have ht : (t:ℝ) ≤ (2:ℝ)^(t:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  dsimp only
  rw [← Real.rpow_natCast (1/2:ℝ) (M/4), ← Real.rpow_natCast (1/2:ℝ) (M/8), hh, hh]
  have he : (2:ℝ)^(-((M/4:ℕ):ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -((M/4:ℕ):ℝ) ≤ 0 from neg_nonpos.mpr (Nat.cast_nonneg _))
  have hB' : 0 ≤ B := zero_le_one.trans hB
  have hu : B+(2:ℝ)^(-((M/4:ℕ):ℝ)) ≤ (2:ℝ)^w := by linarith
  have hc' : (t:ℝ) + -((M/4:ℕ):ℝ) + w*((t-1:ℕ):ℝ) ≤ -((M/8:ℕ):ℝ) := by
    have ht' : ((t-1:ℕ):ℝ) ≤ (t:ℝ) := by exact_mod_cast Nat.sub_le t 1
    have hgap : 2*w*t ≤ ((M/4:ℕ):ℝ) - ((M/8:ℕ):ℝ) := by
      by_cases hz : t = 0
      · rw [hz, Nat.cast_zero, mul_zero]
        exact sub_nonneg.mpr (by exact_mod_cast (show M/8 ≤ M/4 by omega))
      have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hm4 : (M:ℝ) ≤ 4*((M/4:ℕ):ℝ)+3 := by
        exact_mod_cast (show M ≤ 4*(M/4)+3 by omega)
      have hm8 : 8*((M/8:ℕ):ℝ) ≤ (M:ℝ) := by
        exact_mod_cast (show 8*(M/8) ≤ M by omega)
      nlinarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) t)]
    nlinarith [mul_le_mul_of_nonneg_left ht' (zero_le_one.trans hw),
      mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) t)]
  calc
    _ ≤ (2:ℝ)^(t:ℝ)*2^(-((M/4:ℕ):ℝ))*((2:ℝ)^w)^(t-1) := by gcongr
    _ = (2:ℝ)^((t:ℝ) + -((M/4:ℕ):ℝ) + w*((t-1:ℕ):ℝ)) := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc'

theorem letterTensorDecay {d₀ : ℕ} (hd : 42 ≤ d₀) :
    ∀ᶠ m : ℕ in atTop, let R := smoothR m
    ∀ D : ℕ, let M := ⌈precision 0 m D * R^((d₀+1:ℕ):ℝ)⌉₊
    ∀ B : ℝ, 1 ≤ B → B+1 ≤ (2:ℝ)^((m:ℝ)*R^(d₀-4)) →
    ∀ t : ℕ, t ≤ ⌈R⌉₊^2 →
    let ε := (1/2:ℝ)^(M/4)
    (t:ℝ)*ε*(B+ε)^(t-1) ≤ (1/2:ℝ)^(M/8) := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 128)]
    with m hm hr
  let R := smoothR m
  change 128 ≤ R at hr
  have hR : 1 ≤ R := by linarith
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  dsimp only
  intro D B hB hb t ht
  have hw : 1 ≤ (m:ℝ)*R^(d₀-4) :=
    le_trans (by exact_mod_cast hm : (1:ℝ) ≤ (m:ℝ))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
  refine decayOfBudget hB hb hw ?_
  have hc : (⌈R⌉₊ : ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hR₀]
  have ht' : (t:ℝ) ≤ (⌈R⌉₊ : ℝ)^2 := by exact_mod_cast ht
  have ht'' : (t:ℝ) ≤ (2*R)^2 := ht'.trans (pow_le_pow_left₀ (by positivity) hc _)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  refine le_trans ?_ (Nat.le_ceil _)
  have hprec : precision 0 m D = (m:ℝ) := by simp [precision]
  rw [hprec, Real.rpow_natCast]
  calc
    _ ≤ 2*((m:ℝ)*R^(d₀-4))*(2*R)^2*16 := by gcongr
    _ = (m:ℝ)*R^(d₀-4)*(128*R^2) := by ring
    _ ≤ (m:ℝ)*R^(d₀-4)*(R*R^2) := by gcongr
    _ = (m:ℝ)*R^(d₀-4+3) := by rw [pow_add]; ring
    _ ≤ (m:ℝ)*R^(d₀+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)

end Q484.PositiveSection


