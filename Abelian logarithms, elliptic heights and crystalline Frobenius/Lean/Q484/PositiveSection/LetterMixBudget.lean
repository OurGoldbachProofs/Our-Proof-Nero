import Q484.Scales.Paper

namespace Q484.PositiveSection
open Filter Q484.Scales

private theorem mixBound {w d size q : ℝ} {t len : ℕ}
    (hw : 1 ≤ w) (hd : 1 ≤ d) (hs : 0 ≤ size) (hq : 0 ≤ q)
    (hb : (d*size+1)^len ≤ (2:ℝ)^w) (hu : q ≤ (2:ℝ)^(3*w)) :
    (q*d^t*size^t+1)^len ≤ (2:ℝ)^(w*(4*(len:ℝ)+t)) := by
  have hd' : 0 ≤ d := zero_le_one.trans hd
  have hv : 1 ≤ (d*size+1)^t := one_le_pow₀ (by simp [mul_nonneg hd' hs])
  have hq' : q+1 ≤ (2:ℝ)^(w*4) := by
    have htwo : (2:ℝ) ≤ (2:ℝ)^w := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hw
    have h3 : (2:ℝ) ≤ (2:ℝ)^(3*w) := htwo.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [show w*4 = 3*w+w by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : (0:ℝ) ≤ (2:ℝ)^(3*w))]
  have hp : q*d^t*size^t+1 ≤ (q+1)*(d*size+1)^t := by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hq) hv
  calc
    _ ≤ ((q+1)*(d*size+1)^t)^len := pow_le_pow_left₀ (by positivity) hp _
    _ = (q+1)^len * ((d*size+1)^len)^t := by rw [mul_pow, ← pow_mul, mul_comm t len, pow_mul]
    _ ≤ ((2:ℝ)^(w*4))^len * ((2:ℝ)^w)^t :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hq' _)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring

theorem letterMixBudget {m D : ℕ → ℕ} (h : PaperScale m D) (k a : ℕ) :
    ∀ᶠ i in atTop, let R := smoothR (m i)
    let w := (m i:ℝ)*R^(a:ℝ)
    let len := k*(3*2^k)
    ∀ (d size q : ℝ) (t : ℕ), 1 ≤ d → 0 ≤ size → 0 ≤ q →
      (d*size+1)^len ≤ (2:ℝ)^w → t ≤ ⌈R⌉₊^2 → q ≤ (2:ℝ)^(3*w) →
      (q*d^t*size^t+1)^len ≤ (2:ℝ)^((m i:ℝ)*R^((a+5:ℕ):ℝ)) := by
  let len := k*(3*2^k)
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (4+4*(len:ℝ)))] with i hm hr
  let R := smoothR (m i)
  change 4+4*(len:ℝ) ≤ R at hr
  have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) len]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hw : 1 ≤ (m i:ℝ)*R^(a:ℝ) :=
    le_trans (by exact_mod_cast hm : (1:ℝ) ≤ (m i:ℝ))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR (by positivity)))
  dsimp only
  intro d size q t hd hs hq hb ht hu
  have hc : (⌈R⌉₊ : ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hR₀]
  have ht' : (t:ℝ) ≤ (⌈R⌉₊ : ℝ)^2 := by exact_mod_cast ht
  have he : 4*(len:ℝ)+t ≤ R^5 := by
    calc
      _ ≤ 4*(len:ℝ)*R^2+(2*R)^2 :=
        add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
          (ht'.trans (pow_le_pow_left₀ (by positivity) hc _))
      _ = (4+4*(len:ℝ))*R^2 := by ring
      _ ≤ R*R^2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ = R^3 := by ring
      _ ≤ R^5 := pow_le_pow_right₀ hR (by decide)
  refine (mixBound hw hd hs hq hb hu).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change (m i:ℝ)*R^(a:ℝ)*(4*(len:ℝ)+t) ≤ (m i:ℝ)*R^((a+5:ℕ):ℝ)
  rw [Real.rpow_natCast, Real.rpow_natCast, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem letterMixBudgetLog {m D : ℕ → ℕ} (h : PaperScale m D) (k a : ℕ) :
    ∀ᶠ i in atTop, let R := smoothR (m i)
    let w := (m i:ℝ)*R^(a:ℝ)
    let len := k*(3*2^k)
    ∀ t : ℕ, t ≤ ⌈R⌉₊^2 → ∀ y z : ℝ,
      (len:ℝ)*y ≤ w*Real.log 2 → z ≤ w*Real.log 2 →
      (len:ℝ)*(z+(t:ℝ)*y) ≤ (m i:ℝ)*R^((a+5:ℕ):ℝ)*Real.log 2 := by
  let len := k*(3*2^k)
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (4+4*(len:ℝ)))] with i hm hr
  let R := smoothR (m i)
  change 4+4*(len:ℝ) ≤ R at hr
  have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) len]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hw : 1 ≤ (m i:ℝ)*R^(a:ℝ) :=
    le_trans (by exact_mod_cast hm : (1:ℝ) ≤ (m i:ℝ))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR (by positivity)))
  dsimp only
  intro t ht y z hy hz
  have hc : (⌈R⌉₊ : ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hR₀]
  have ht' : (t:ℝ) ≤ (⌈R⌉₊ : ℝ)^2 := by exact_mod_cast ht
  have he : 4*(len:ℝ)+t ≤ R^5 := by
    calc
      _ ≤ 4*(len:ℝ)*R^2+(2*R)^2 :=
        add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
          (ht'.trans (pow_le_pow_left₀ (by positivity) hc _))
      _ = (4+4*(len:ℝ))*R^2 := by ring
      _ ≤ R*R^2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ = R^3 := by ring
      _ ≤ R^5 := pow_le_pow_right₀ hR (by decide)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he' : (len:ℝ)+t ≤ R^5 := by linarith [Nat.cast_nonneg (α := ℝ) len]
  let w := (m i:ℝ)*R^(a:ℝ)
  change 1 ≤ w at hw
  have hw' := zero_le_one.trans hw
  change (len:ℝ)*(z+(t:ℝ)*y) ≤ (m i:ℝ)*R^((a+5:ℕ):ℝ)*Real.log 2
  calc
    _ = (len:ℝ)*z+(t:ℝ)*((len:ℝ)*y) := by ring
    _ ≤ (len:ℝ)*(w*Real.log 2)+(t:ℝ)*(w*Real.log 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))
    _ = ((len:ℝ)+t)*(w*Real.log 2) := by ring
    _ ≤ R^5*(w*Real.log 2) := mul_le_mul_of_nonneg_right he' (mul_nonneg hw' hl)
    _ = _ := by
      unfold w
      rw [Real.rpow_natCast, Real.rpow_natCast, pow_add]
      ring

end Q484.PositiveSection
