import Q484.MovingCompare.ProperCount
import Q484.MovingCompare.FullScale
import Q484.Scales.Absorption

namespace Q484.MovingCompare
open Q484.Scales Filter Real
set_option maxHeartbeats 2500000

theorem proper_scale {m D : ℕ → ℕ} (scale : PaperScale m D) (k d : ℕ) :
    ∀ᶠ i in atTop,
      let L := ⌈(X (m i))^3⌉₊
      let p := (1+d*L)^k-(d*L)^k
      let J' := ⌈(m i : ℝ)*smoothR (m i)^20⌉₊
      log ((m i ^ k : ℕ) : ℝ) ≤ ((k : ℝ)+4)*X (m i) ∧
      log ((jetOrder (m i) : ℝ)+d) ≤ ((k : ℝ)+4)*X (m i) ∧
      log ((J' : ℝ)+p) ≤ ((k : ℝ)+4)*X (m i) ∧
      p ≤ (1+d)^k * L^(k-1) := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  filter_upwards [full_scale scale (k-1),full_scale scale 1,
    scale.absorb (k-1) (((1+d)^k : ℕ) : ℝ) 1 0 h1,
    scale.absorb 1 1 0 40 h1, (scale.D_m 1 h1).def h1,
    scale.m_top.eventually (eventually_ge_atTop 3),
    scale.m_top.eventually (eventually_ge_atTop d),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)]
    with i hL hpos ha hr hD hm hd hR
  intro L p J'
  have hl : 1 ≤ L := by
    change 0 < L
    simpa only [pow_one] using hpos.1
  have hp := proper_count k d L hl
  have hm' : (3 : ℝ) ≤ m i := by exact_mod_cast hm
  have hmi : (1 : ℝ) ≤ m i := by linarith
  have hmi' := zero_lt_one.trans_le hmi
  have hR' : 1 ≤ smoothR (m i) := hR
  simp only [Real.rpow_one, Real.rpow_zero, mul_one, one_mul] at ha hr
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    one_mul] at hD
  have hp' : (p : ℝ) ≤ m i := by
    refine le_trans ?_ (ha.trans hD)
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (hp.trans (Nat.mul_le_mul_left _ hL.2.1))
  have h40 : smoothR (m i)^40 ≤ (m i : ℝ) := by
    rw [← Real.rpow_natCast (smoothR (m i)) 40, Nat.cast_ofNat]
    exact hr.trans hD
  have hx : log (m i : ℝ) ≤ X (m i) := by
    unfold X Real.logb
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact mul_le_of_le_one_right (Real.log_nonneg hmi)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hlog (r y : ℝ) (hr1 : 1 ≤ r) (hrm : r ≤ m i) (hy : 0 ≤ y) (hym : y ≤ m i) :
      log ((⌈(m i : ℝ)*r⌉₊ : ℝ)+y) ≤ ((k : ℝ)+4)*X (m i) := by
    have hmr := one_le_mul_of_one_le_of_one_le hmi hr1
    have hc := Nat.le_ceil ((m i : ℝ)*r)
    have hc' := Nat.ceil_lt_add_one (zero_le_one.trans hmr)
    have hs : (⌈(m i : ℝ)*r⌉₊ : ℝ)+y ≤ (m i : ℝ)^3 := by
      have h₂ : (m i : ℝ) ≤ (m i : ℝ)^2 := by nlinarith
      have h₃ := mul_le_mul_of_nonneg_right hm' (sq_nonneg (m i : ℝ))
      linarith only [hc',mul_le_mul_of_nonneg_left hrm hmi'.le,hym,h₂,h₃,hmi]
    refine (Real.log_le_log (by linarith only [hy,hc,hmr]) hs).trans ?_
    rw [Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) hx
      (Real.log_nonneg hmi) (by positivity)
  refine ⟨?_,hlog _ _ (one_le_pow₀ hR') h40 (by positivity) (by exact_mod_cast hd),
    hlog _ _ (one_le_pow₀ hR') ((pow_le_pow_right₀ hR' (by decide : 20 ≤ 40)).trans h40)
      (Nat.cast_nonneg p) hp',hp⟩
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_mul (by linarith) hx (Real.log_nonneg hmi) (by positivity)

end Q484.MovingCompare
