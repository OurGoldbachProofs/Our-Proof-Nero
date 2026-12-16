import Q484.Scales.Dyadic
import Q484.Scales.Absorption

namespace Q484.Scales
open Filter

private theorem coord_sum {A B C L M N m r card : ℝ}
    (hl : 0 < L) (hm : 0 < M) (hn : 0 < N) (hc : 0 < card)
    (ha : 4 * A * L ≤ N) (hb : 4 * B * L ≤ m) (hmn : m * m ≤ N)
    (hp : 0 ≤ m) (hC : 0 ≤ C) (hc' : 2 * C ≤ M)
    (hr : r / card ≤ (L*M)⁻¹) :
    (A + B*m)/N + C * (r/card) ≤ (card/L)/card := by
  have h₁ : (A + B*m)/N ≤ (1/2)/L := by
    rw [div_le_div_iff₀ hn hl]
    linarith only [ha, (mul_le_mul_of_nonneg_right hb hp).trans hmn]
  have h₂ : C * (r/card) ≤ (1/2)/L := by
    refine (mul_le_mul_of_nonneg_left hr hC).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hl hm) hl]
    linarith only [mul_le_mul_of_nonneg_left hc' hl.le]
  apply (add_le_add h₁ h₂).trans
  field_simp
  linarith

private theorem coord_radius {U R N : ℝ} {s : ℕ} (hu : 0 < U) (hr : 1 ≤ R)
    (h : 4 * U^12403 ≤ R) (hs : (2 : ℝ)^s * R^20 ≤ N) :
    4 * ((2^(s-1) * ⌊(U^801)^3/2⌋₊ : ℕ) : ℝ) * U^10000 ≤ N := by
  have h₂ : (2 : ℝ)^(s-1) ≤ (2 : ℝ)^s := pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1)
  have hf : (⌊(U^801)^3/2⌋₊ : ℝ) ≤ U^2403 := by
    apply (Nat.floor_le (by positivity : 0 ≤ (U^801)^3/2)).trans
    rw [← pow_mul]
    exact div_le_self (by positivity) (by norm_num)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ 4 * ((2 : ℝ)^s * U^2403) * U^10000 := by gcongr
    _ = (2 : ℝ)^s * (4 * U^12403) := by
      rw [show (12403 : ℕ) = 2403 + 10000 by decide, pow_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h.trans (by
      simpa using pow_le_pow_right₀ hr (by decide : 1 ≤ 20))) (by positivity : 0 ≤ (2 : ℝ)^s)).trans hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem PaperScale.coordinate_ratio {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let radius := 2^(gridS k (m i)-1) * ⌊(U^801)^3/2⌋₊
      ∀ r card : ℕ, 0 < card → (r : ℝ)/card ≤ (U^11000)⁻¹ →
      ((radius : ℝ) + k * ((2 : ℝ)^k * (k * (m i : ℝ)))) / ((m i ^ k : ℕ) : ℝ) +
        k * (3 * (2 : ℝ)^k) * ((r : ℝ) / card) ≤ ((card : ℝ)/U^10000)/card := by
  have hk' : 0 < k := by omega
  let B := (k : ℝ) * ((2 : ℝ)^k * k)
  let C := (k : ℝ) * (3 * (2 : ℝ)^k)
  have ht : Tendsto (fun i => (auxU k (m i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((U_top hk').comp h.m_top)
  filter_upwards [h.grid_dyadic hk', ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2*C)), h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k ((12403 : ℕ) : ℝ) (show (0 : ℝ) < 1 by norm_num)).def
      (show (0 : ℝ) < 1/4 by norm_num),
    h.absorb k (4*B) ((10000 : ℕ) : ℝ) 0 (show (0 : ℝ) < 1 by norm_num),
    (h.D_m 1 (show (0 : ℝ) < 1 by norm_num)).def (show (0 : ℝ) < 1 by norm_num)]
    with i hs hu hc hm hR ha hb hd
  intro U radius r card hcard hr
  have hp : 0 < U := zero_lt_one.trans_le hu
  have hm' : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm'
  have hr' := smoothR_pos (m i)
  simp only [Real.rpow_one, Real.rpow_natCast, Real.rpow_zero, mul_one, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_pos hr',
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 12403)] at ha hb hd
  have ha' : 4 * U^12403 ≤ smoothR (m i) := by unfold U; linarith only [ha]
  have hc' : 2*C ≤ U^1000 := hc.trans (by simpa using pow_le_pow_right₀ (show 1 ≤ U from hu) (by decide : 1 ≤ 1000))
  rw [Nat.cast_pow]
  have he : (k : ℝ) * ((2 : ℝ)^k * (k * (m i : ℝ))) = B * (m i : ℝ) := by unfold B; ring
  rw [he]
  rw [show (11000 : ℕ) = 10000 + 1000 by decide, pow_add] at hr
  exact coord_sum (by positivity) (by positivity) (by positivity) (Nat.cast_pos.mpr hcard)
    (coord_radius hp hR ha' hs.2) (hb.trans hd)
    (by rw [← sq]; exact pow_le_pow_right₀ hm' hk) hm0.le (by positivity) hc' hr


private theorem coord_grid_radius {m s : ℕ} {N : ℝ} (hr : 4 ≤ smoothR m)
    (hs : (2 : ℝ)^s * smoothR m^20 ≤ N) :
    4 * ((2^(s-1) * ⌊(gridY m)^3/2⌋₊ : ℕ) : ℝ) * smoothR m^10 ≤ N := by
  have h₂ : (2 : ℝ)^(s-1) ≤ (2 : ℝ)^s := pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1)
  have hp := smoothR_pos m
  have hf : (⌊(gridY m)^3/2⌋₊ : ℝ) ≤ smoothR m := by
    rw [gridY_cube]
    exact (Nat.floor_le (by positivity)).trans (div_le_self hp.le (by norm_num))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ smoothR m * ((2 : ℝ)^s * smoothR m) * smoothR m^10 := by gcongr
    _ = (2 : ℝ)^s * smoothR m^12 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (show 1 ≤ smoothR m by linarith) (by decide : 12 ≤ 20)) (by positivity : 0 ≤ (2 : ℝ)^s)).trans hs

theorem PaperScale.coordinate_ratio_grid {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let radius := 2^(gridS k (m i)-1) * ⌊(gridY (m i))^3/2⌋₊
      ∀ r card : ℕ, 0 < card → (r : ℝ)/card ≤ (R^18)⁻¹ →
      ((radius : ℝ) + k * ((2 : ℝ)^k * (k * (m i : ℝ)))) / ((m i ^ k : ℕ) : ℝ) +
        k * (3 * (2 : ℝ)^k) * ((r : ℝ) / card) ≤ ((card : ℝ)/R^10)/card := by
  let B := (k : ℝ) * ((2 : ℝ)^k * k)
  let C := (k : ℝ) * (3 * (2 : ℝ)^k)
  have he := exp_little (F := fun i => smoothR (m i)) (G := fun i => (m i:ℝ))
    (Eventually.of_forall fun _ => smoothR_pos _)
    (tendsto_natCast_atTop_atTop.comp h.m_top) (h.log_R.trans h.log_D)
    ((11:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)
  have ht := smooth_top.comp h.m_top
  filter_upwards [h.grid_dyadic (show 0 < k by omega), ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (2*C)), ht.eventually (eventually_ge_atTop (4*B)),
    h.m_top.eventually (eventually_ge_atTop 1), he.def (show (0:ℝ) < 1 by norm_num)]
    with i hs hu hc hb hm hd
  intro R radius r card hcard hr
  have hp : 0 < R := smoothR_pos _
  have h1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 4) hu
  have hm' : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm'
  simp only [Real.rpow_one, Real.rpow_natCast, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (pow_nonneg (smoothR_pos (m i)).le 11)] at hd
  have hb' : 4*B*R^10 ≤ (m i : ℝ) := by
    apply (mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le 10)).trans
    change R * R^10 ≤ (m i : ℝ)
    rw [← pow_succ']
    exact hd
  have hc' : 2*C ≤ R^8 := hc.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 8))
  rw [Nat.cast_pow]
  have he' : (k : ℝ) * ((2 : ℝ)^k * (k * (m i : ℝ))) = B * (m i : ℝ) := by unfold B; ring
  rw [he']
  rw [show (18 : ℕ) = 10 + 8 by decide, pow_add] at hr
  exact coord_sum (by positivity) (by positivity) (by positivity) (Nat.cast_pos.mpr hcard)
    (coord_grid_radius (m := m i) hu hs.2) hb'
    (by rw [← sq]; exact pow_le_pow_right₀ hm' hk) hm0.le (by positivity) hc' hr

end Q484.Scales
