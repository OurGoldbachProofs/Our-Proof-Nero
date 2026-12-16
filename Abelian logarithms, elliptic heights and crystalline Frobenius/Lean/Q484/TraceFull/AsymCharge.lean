import Q484.Quant.StationOriginalCard
import Q484.Quant.StationOriginalCost
import Q484.Criterion.CorrectedFrob

namespace Q484.TraceFull
open Q484.Scales Q484.Tensor Q484.Quant Q484.Criterion Filter

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem chargeExplicit {u W H z rows dim : ℝ} {t q f : ℕ}
    (hu : 8 ≤ u) (ht : (t : ℝ) = u^100)
    (hW : 0 ≤ W) (hh : H ≤ W)
    (hq : 8 * (W + W*u^100 + u^350) ≤ (q : ℝ))
    (hbig : 8 * u^390 ≤ (q : ℝ)) (hf : (f : ℝ) ≤ (2 : ℝ)^u)
    (hr0 : 0 ≤ rows) (hr : rows ≤ (2 : ℝ)^(u^110))
    (hz : 0 ≤ z) (hzd : z ≤ dim) (hd : dim ≤ (2 : ℝ)^(u^10)) :
    rows * (t * ((2 : ℝ)^(-(u^400)) * z) * (1 + (2 : ℝ)^(-(u^400)) * z)^t) +
      f * (2 : ℝ)^(-(q : ℤ)) * (rows * (1 + dim * (2 : ℝ)^H)^t) ≤
      (2 : ℝ)^(-(u^390)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := zero_le_one.trans h1
  have hd0 := hz.trans hzd
  have he : (2 : ℝ)^(-(u^400)) * z ≤ (2 : ℝ)^(-(u^400) + u^10) := by
    rw [Real.rpow_add h2]
    exact mul_le_mul_of_nonneg_left (hzd.trans hd) (by positivity)
  have he1 : (2 : ℝ)^(-(u^400)) * z ≤ 1 := he.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith only [pow_le_pow_right₀ h1 (by decide : 10 ≤ 400)]))
  have ht' : (t : ℝ) ≤ (2 : ℝ)^(t : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have hp : (1 + (2 : ℝ)^(-(u^400)) * z)^t ≤ (2 : ℝ)^(t : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [he1]) _
  have hgap : 8 * u^390 ≤ u^400 := by
    rw [show (400 : ℕ) = 10 + 390 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (hu.trans (le_self_pow₀ h1 (by decide))) (by positivity)
  have h390 := one_le_pow₀ h1 (n := 390)
  have h100 := pow_le_pow_right₀ h1 (by decide : 100 ≤ 390)
  have h110 := pow_le_pow_right₀ h1 (by decide : 110 ≤ 390)
  have first : rows * (t * ((2 : ℝ)^(-(u^400)) * z) * (1 + (2 : ℝ)^(-(u^400)) * z)^t) ≤
      (2 : ℝ)^(-(u^390) - 1) := by
    refine (mul_le_mul hr (mul_le_mul (mul_le_mul ht' he (by positivity) (by positivity))
      hp (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_add h2, ht]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hgap, h100, h110, h390, pow_le_pow_right₀ h1 (by decide : 10 ≤ 390)]
  have hm : 1 + dim * (2 : ℝ)^H ≤ (2 : ℝ)^(1 + (u^10 + W)) := by
    have hbase : 1 ≤ (2 : ℝ)^(u^10 + W) := Real.one_le_rpow (by norm_num) (by positivity)
    rw [Real.rpow_add h2, Real.rpow_one, two_mul]
    refine add_le_add hbase ?_
    rw [Real.rpow_add h2]
    exact mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le (by norm_num) hh)
      (by positivity) (by positivity)
  have second : f * (2 : ℝ)^(-(q : ℤ)) * (rows * (1 + dim * (2 : ℝ)^H)^t) ≤
      (2 : ℝ)^(-(u^390) - 1) := by
    have heq : (2 : ℝ)^(-(q : ℤ)) = (2 : ℝ)^(-(q : ℝ)) := by
      rw [zpow_neg, zpow_natCast, Real.rpow_neg h2.le, Real.rpow_natCast]
    rw [heq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity))
      (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hm t) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_natCast ((2 : ℝ)^(1 + (u^10 + W))) t, ← Real.rpow_mul h2.le,
      ← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_add h2, ht]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmul : u^10 * u^100 = u^110 := (pow_add u 10 100).symm
    linarith only [hmul, h100, h110, h390, le_self_pow₀ h1 (by decide : (390 : ℕ) ≠ 0),
      hq, hbig, hW, pow_nonneg hu0 350]
  refine (add_le_add first second).trans ?_
  rw [← two_mul]
  conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem asymCharge {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (c : ℝ) (e : ℕ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let u := (U : ℝ)
      let q := upperQ α (m i) (D i)
      let t := U^100
      ∀ (bits width f : ℕ) (H : ℝ)
        (Z : EuclideanSpace ℂ ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))),
        bits ≤ U → width ≤ 2^U → f ≤ m i ^ e → H ≤ (m i : ℝ) * smoothR (m i)^c →
        (∀ a b, ‖Z (a,b)‖ ≤ 1) →
        Real.sqrt (Fintype.card (StationStreams bits width t)) *
          (t * ((2 : ℝ)^(-(u^400)) * ‖Z‖) * (1 + (2 : ℝ)^(-(u^400)) * ‖Z‖)^t) +
        f * (2 : ℝ)^(-(q : ℤ)) *
          (Real.sqrt (Fintype.card (StationStreams bits width t)) *
            (1 + Real.sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
              (2 : ℝ)^H)^t) ≤ (2 : ℝ)^(-(u^390)) := by
  filter_upwards [h.upper_envelope hk ha c, h.m_top.eventually (grid_size hk e),
    h.absorb k 8 (↑(390 : ℕ)) 0 (show 0 < α/2 by positivity),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_gt_atTop 0)]
    with i env hgrid h390 hm hd
  intro U u q t bits width f H Z hb hw hf hH hZ
  obtain ⟨hu, h12, _, _, _, hq⟩ := env
  change 8 ≤ u at hu
  have hU : 8 ≤ U := by exact_mod_cast (show (8 : ℝ) ≤ (U : ℝ) from hu)
  have hm1 : 1 ≤ (m i : ℝ) := by exact_mod_cast hm
  simp only [Real.rpow_natCast, Real.rpow_zero, mul_one] at h390
  have hbig : 8 * u^390 ≤ (q : ℝ) :=
    h390.trans ((le_mul_of_one_le_left (by linarith only [h12] :
      0 ≤ (D i : ℝ)^(α/2)) hm1).trans (upperQ_bounds (by omega : 0 < m i) hd h12).1)
  have hfc : (f : ℝ) ≤ (2 : ℝ)^(U : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hf.trans hgrid
  have hnorm := corrected_frob_bound Z 0 zero_le_one
    (fun j => by simpa using hZ j.1 j.2)
  rw [sub_zero, mul_one] at hnorm
  refine chargeExplicit hu (by unfold t u; rw [Nat.cast_pow])
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _))
    hH hq hbig hfc (Real.sqrt_nonneg _) (station_original_card hU hb hw)
    (norm_nonneg _) hnorm ?_
  have hb' : (bits : ℝ) ≤ u := by unfold u; exact_mod_cast hb
  have hs : 3 * (bits : ℝ) + 2 * (U : ℝ) ≤ u^10 := by
    change 3 * (bits : ℝ) + 2 * u ≤ u^10
    calc
      _ ≤ u^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ u) (by decide : 2 ≤ 10)
  have hdim := disc_stream_size (t := 1) hw hs
  simpa only [StationStreams, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    pow_one, Nat.cast_one, one_mul] using hdim

end Q484.TraceFull
