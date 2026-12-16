import Q484.Scales.Paper

namespace Q484.Scales.PaperScale
open Filter Asymptotics

variable {m D : ℕ → ℕ} (h : PaperScale m D)
include h

theorem absorb (k : ℕ) (C e f : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, C * (auxU k (m i):ℝ)^e * smoothR (m i)^f ≤ (D i:ℝ)^a := by
  have top := smooth_top.comp h.m_top
  filter_upwards [top.eventually (eventually_ge_atTop C),
    (h.U_R k e (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num),
    (h.R_D (2+f) ha).def (show (0:ℝ) < 1 by norm_num)] with i hc hu hd
  have hr := smoothR_pos (m i)
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) e
  rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp,
    abs_of_pos hr] at hu
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hd
  refine le_trans ?_ hd
  rw [Real.rpow_add hr, Real.rpow_two, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc hu hp hr.le) (Real.rpow_pos_of_pos hr _).le

theorem precision_square (a c : ℝ) :
    ∀ᶠ i in atTop, precision a (m i) (D i) * smoothR (m i)^c ≤ (m i:ℝ)^2 := by
  have ht := h.precision_ratio a c
  filter_upwards [ht.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    h.m_top.eventually (eventually_gt_atTop 1), h.D_top.eventually (eventually_gt_atTop 0)]
    with i hi hm hd
  have hm' : (1:ℝ) < m i := by exact_mod_cast hm
  have hl := Real.log_pos hm'
  have hr := smoothR_pos (m i)
  have hp : 0 < precision a (m i) (D i) * smoothR (m i)^c := by unfold precision; positivity
  refine (Real.log_le_log_iff hp (by positivity)).mp ?_
  rw [Real.log_pow, Nat.cast_ofNat]
  exact ((div_lt_iff₀ hl).mp hi).le

theorem threshold {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop, C ≤ (D i:ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp h.D_top)).eventually
    (eventually_ge_atTop C)

theorem jet_order :
    ∀ᶠ i in atTop, (m i:ℝ) * smoothR (m i)^40 ≤ (jetOrder (m i):ℝ) ∧
      (jetOrder (m i):ℝ) ≤ 2 * (m i:ℝ) * smoothR (m i)^40 := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hm hr
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hr' : 1 ≤ smoothR (m i) := hr
  have hx := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hr' (n := 40))
  unfold jetOrder
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]⟩

end Q484.Scales.PaperScale
