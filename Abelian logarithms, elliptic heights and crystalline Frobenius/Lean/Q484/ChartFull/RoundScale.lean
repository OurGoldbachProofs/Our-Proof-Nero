import Q484.ChartFull.Round
import Q484.PositiveSection.LetterBitsUpper
import Q484.Scales.LogScale

namespace Q484.ChartFull
open Filter Q484.Scales

private theorem logExpRound {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (bits : ℕ) :
    Real.log (1 + (Real.exp t * Real.exp r + 2 / (2 : ℝ)^bits)) ≤ 3 + (t + r) := by
  have hu := one_le_mul_of_one_le_of_one_le (Real.one_le_exp ht) (Real.one_le_exp hr)
  have hb : 2 / (2 : ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine (Real.log_le_log (by positivity)
    (show 1 + (Real.exp t * Real.exp r + 2 / (2 : ℝ)^bits) ≤
      4 * (Real.exp t * Real.exp r) by linarith)).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp]
  exact add_le_add (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) le_rfl

private theorem roundAbsorb {m d M : ℕ} {R K : ℝ} (hr : 1 ≤ R) (hk : 0 ≤ K)
    (hK : 3*K ≤ R) (hM : (M:ℝ)+1 ≤ 3*((m:ℝ)*R^(d+1))) :
    K * ((M:ℝ)+1) * R ≤ (m:ℝ) * R^(d+3) := by
  have hr' := zero_lt_one.trans_le hr
  calc
    _ ≤ K * (3*((m:ℝ)*R^(d+1))) * R := by gcongr
    _ = (3*K) * ((m:ℝ)*R^(d+1)) * R := by ring
    _ ≤ R * ((m:ℝ)*R^(d+1)) * R := by gcongr
    _ = _ := by ring

theorem roundScale (C k w d₀ : ℕ) {A F : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let M := ⌈(m:ℝ)*R^((d₀+1:ℕ):ℝ)⌉₊
    let D := C*(M+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    (D:ℝ) ≤ (m:ℝ)*R^(d₀+3) ∧ (bits:ℝ) ≤ (m:ℝ)*R^(d₀+3) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ ((D:ℝ)+1)^k * (Real.exp (A*M)*Real.exp (F*m)+2/(2:ℝ)^bits) →
      Real.log (1+x) ≤ (m:ℝ)*R^(d₀+3) := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop (3*(C:ℝ))),
    smooth_top.eventually (eventually_ge_atTop (3*((C:ℝ)*(k+3*w)+3))),
    smooth_top.eventually (eventually_ge_atTop (3*((k:ℝ)*C+3+A+F)))]
    with m hm hr hc hb hl
  intro R M D bits
  have hr' : 1 ≤ R := hr
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hpow : 1 ≤ R^(d₀+1) := one_le_pow₀ hr'
  have hx := one_le_mul_of_one_le_of_one_le hm' hpow
  have hM : (M:ℝ)+1 ≤ 3*((m:ℝ)*R^(d₀+1)) := by
    dsimp only [M]
    rw [Real.rpow_natCast]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  have hlow : (m:ℝ) ≤ M := by
    dsimp only [M]
    rw [Real.rpow_natCast]
    exact (le_mul_of_one_le_right (by positivity) hpow).trans (Nat.le_ceil _)
  have hd : (D:ℝ) = C*((M:ℝ)+1) := by simp [D]
  refine ⟨?_, (Q484.PositiveSection.letterBitsLinear C k w M hr').trans
    (roundAbsorb hr' (by positivity) hb hM), ?_⟩
  · rw [hd]
    exact (le_mul_of_one_le_right (by positivity) hr').trans
      (roundAbsorb hr' (by positivity) hc hM)
  intro x hnon hbound
  refine (massLog (by positivity) hnon hbound).trans ?_
  refine (add_le_add le_rfl (logExpRound (show 0 ≤ A*(M:ℝ) by positivity)
    (show 0 ≤ F*(m:ℝ) by positivity) bits)).trans ?_
  refine le_trans ?_ (roundAbsorb hr' (by positivity) hl hM)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hr')
  rw [hd]
  linarith only [mul_le_mul_of_nonneg_left hlow hF, hA, hF, Nat.cast_nonneg (α := ℝ) M]

end Q484.ChartFull
