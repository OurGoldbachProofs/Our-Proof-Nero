import Q484.Scales.Dyadic
import Q484.Scales.CriterionBudget
import Q484.Scales.CoordinateSize

namespace Q484.Scales
open Filter

private theorem floor_cube_half {u y : ℝ} {e : ℕ} (hu : 0 ≤ u) (hy : 0 < y)
    (h : u^(e*3) ≤ y) : (⌊(u^e)^3/2⌋₊:ℝ) < y := by
  rw [← pow_mul]
  exact (Nat.floor_le (by positivity)).trans_lt
    ((div_le_div_of_nonneg_right h (by norm_num)).trans_lt (half_lt_self hy))

set_option maxRecDepth 8192 in
theorem PaperScale.coordinate_dyadic_aux {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, let U := auxU k (m i); let s := gridS k (m i);
      ∀ m₁ : ℕ, 0 < m₁ → (m i)^(k*m₁) ≤ 2^U →
      m₁*s+1 ≤ U ∧ k*(3*2^k) ≤ U ∧ 0 < m₁*s ∧ ((m₁*s : ℕ) : ℝ) ≤ U ∧
      2^(s-1)*⌊((U:ℝ)^801)^3/2⌋₊ < (m i)^k := by
  have he := exp_little (F := fun i => smoothR (m i)) (G := fun i => (m i:ℝ))
    (Eventually.of_forall fun _ => smoothR_pos _)
    (tendsto_natCast_atTop_atTop.comp h.m_top) (h.log_R.trans h.log_D)
    ((20:ℕ):ℝ) (show 0 < (k:ℝ) by positivity)
  have hu := h.U_R k ((2403:ℕ):ℝ) (show 0 < ((20:ℕ):ℝ) by norm_num)
  filter_upwards [h.grid_dyadic hk,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop (k*(3*2^k))),
    (smooth_top.comp h.m_top).eventually (eventually_gt_atTop 1),
    he.def (show (0:ℝ) < 1/2 by norm_num), hu.def zero_lt_one] with i hd hn hr he' hu'
  intro U s m₁ hm₁ hg
  change 1 < smoothR (m i) at hr
  have hp := smoothR_pos (m i)
  have hR : 1 < smoothR (m i)^20 := one_lt_pow₀ hr (by decide)
  simp only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hp.le 20),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (m i)) k)] at he'
  have hs : 1 ≤ s := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    have hx : 2 ≤ (m i:ℝ)^k / smoothR (m i)^20 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) hx
  have hlt : (2:ℕ)^s < (m i)^k := by
    have hlt' : (2:ℝ)^s < (m i:ℝ)^k :=
      (lt_mul_of_one_lt_right (by positivity) hR).trans_le hd.2
    exact_mod_cast hlt'
  have hsU : m₁*s+1 ≤ U := by
    have ht := (Nat.pow_lt_pow_left hlt hm₁.ne').trans_le
      (show ((m i)^k)^m₁ ≤ 2^U by rw [← pow_mul]; exact hg)
    rw [← pow_mul, mul_comm s] at ht
    exact lt_of_not_ge fun hge => (not_le_of_gt ht) (Nat.pow_le_pow_right (by decide) hge)
  refine ⟨hsU, hn, Nat.mul_pos hm₁ hs, Nat.cast_le.mpr (Nat.le_of_succ_le hsU), ?_⟩
  change ‖(U:ℝ)^((2403:ℕ):ℝ)‖ ≤ 1 * ‖smoothR (m i)^((20:ℕ):ℝ)‖ at hu'
  simp only [Real.rpow_natCast, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (pow_nonneg hp.le 20),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) U) 2403)] at hu'
  have hf : (⌊((U:ℝ)^801)^3/2⌋₊:ℝ) < smoothR (m i)^20 := by
    exact floor_cube_half (e := 801) (Nat.cast_nonneg U) (pow_pos hp 20) hu'
  have ht : (2:ℝ)^(s-1) * (⌊((U:ℝ)^801)^3/2⌋₊:ℝ) < (m i:ℝ)^k := by
    refine lt_of_lt_of_le ?_ hd.2
    exact (mul_lt_mul_of_pos_left hf (by positivity : (0:ℝ) < 2^(s-1))).trans_le
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1)) (by positivity))
  exact_mod_cast ht

theorem PaperScale.coordinate_dyadic {m D : ℕ → ℕ} (h : PaperScale m D)
    {k m₁ : ℕ} (hk : 0 < k) (hm₁ : 0 < m₁) :
    ∀ᶠ i in atTop, let U := auxU k (m i); let s := gridS k (m i);
      m₁*s+1 ≤ U ∧ k*(3*2^k) ≤ U ∧ 0 < m₁*s ∧ ((m₁*s : ℕ) : ℝ) ≤ U ∧
      2^(s-1)*⌊((U:ℝ)^801)^3/2⌋₊ < (m i)^k := by
  filter_upwards [h.coordinate_dyadic_aux hk, h.m_top.eventually (grid_size hk (k*m₁))]
    with i hi hg
  exact hi m₁ hm₁ hg

theorem PaperScale.coordinate_dyadic_varying {m D : ℕ → ℕ} (h : PaperScale m D)
    {k b : ℕ} (hk : 0 < k) (hb : 0 < b) :
    ∀ᶠ i in atTop, let U := auxU k (m i); let s := gridS k (m i);
      let m₁ := b * ⌈(X (m i))^3⌉₊^k;
      m₁*s+1 ≤ U ∧ k*(3*2^k) ≤ U ∧ 0 < m₁*s ∧ ((m₁*s : ℕ) : ℝ) ≤ U ∧
      2^(s-1)*⌊((U:ℝ)^801)^3/2⌋₊ < (m i)^k := by
  filter_upwards [h.coordinate_dyadic_aux hk,
    h.m_top.eventually (coordinate_half_varying hk (k*b)),
    h.m_top.eventually (eventually_ge_atTop 2)] with i hi hg hm
  intro U s m₁
  have hx : 0 < X (m i) := div_pos
    (Real.log_pos (by exact_mod_cast (show 1 < m i by omega)))
    (Real.log_pos (by norm_num))
  apply hi m₁ (Nat.mul_pos hb (pow_pos (Nat.ceil_pos.mpr (pow_pos hx 3)) k))
  refine le_trans ?_ (hg.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2)))
  apply Nat.pow_le_pow_right (by omega)
  unfold m₁
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem PaperScale.coordinate_gridY_rad {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, 2^(gridS k (m i)-1)*⌊gridY (m i)^3/2⌋₊ < (m i)^k := by
  filter_upwards [h.grid_dyadic hk,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hd hr
  change 1 ≤ smoothR (m i) at hr
  have hp := smoothR_pos (m i)
  rw [gridY_cube]
  have hf : (⌊smoothR (m i)/2⌋₊:ℝ) < smoothR (m i)^20 := by
    refine (Nat.floor_le (by positivity)).trans_lt ((half_lt_self hp).trans_le ?_)
    simpa using pow_le_pow_right₀ hr (show 1 ≤ (20:ℕ) by decide)
  have ht : (2:ℝ)^(gridS k (m i)-1) * (⌊smoothR (m i)/2⌋₊:ℝ) < (m i:ℝ)^k := by
    refine lt_of_lt_of_le ?_ hd.2
    exact (mul_lt_mul_of_pos_left hf (by positivity : (0:ℝ) < 2^(gridS k (m i)-1))).trans_le
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1)) (by positivity))
  exact_mod_cast ht

end Q484.Scales
