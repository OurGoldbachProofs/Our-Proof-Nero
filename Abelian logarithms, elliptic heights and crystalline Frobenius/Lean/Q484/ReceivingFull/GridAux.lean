import Q484.Scales.Paper

namespace Q484.ReceivingFull
open Filter Q484.Scales

variable {m D : ℕ → ℕ}

theorem gridPrecision (h : PaperScale m D) (E : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, (m i:ℝ) * smoothR (m i)^E ≤ precision a (m i) (D i) := by
  filter_upwards [(h.R_D E (show 0 < 2*a by positivity)).def zero_lt_one] with i hi
  have hr := smoothR_pos (m i)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hi
  exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)

theorem gridAux (h : PaperScale m D) (k : ℕ) {z : ℝ} (hz : 64 ≤ z) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let t := ⌈R^31⌉₊^2
      let n₀ := ⌊R^20⌋₊
      100 ≤ R ∧ Real.log ((m i ^ k : ℕ):ℝ) ≤ R^z ∧ (t:ℝ) ≤ R^z ∧ n₀^2 ≤ t := by
  have top := smooth_top.comp h.m_top
  filter_upwards [top.eventually (eventually_ge_atTop 100),
    top.eventually (eventually_ge_atTop (k:ℝ)), h.m_top.eventually (eventually_ge_atTop 2),
    (h.U_R 1 1 zero_lt_one).def zero_lt_one] with i hr hk hm hu
  intro R t n₀
  change 100 ≤ R at hr
  change (k:ℝ) ≤ R at hk
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  refine ⟨hr,?_,?_,?_⟩
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2m : (2:ℝ) ≤ m i := by exact_mod_cast hm
    have hx : 1 ≤ X (m i) := by
      unfold X Real.logb
      rw [le_div_iff₀ h2, one_mul]
      exact Real.log_le_log (by norm_num) h2m
    have hl : Real.log (m i:ℝ) ≤ X (m i) := by
      have he : Real.log (m i:ℝ) = X (m i) * Real.log 2 :=
        (div_mul_cancel₀ _ h2.ne').symm
      rw [he]
      exact mul_le_of_le_one_right (by linarith)
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    have hl' : Real.log (m i:ℝ) ≤ (auxU 1 (m i):ℝ) := by
      refine hl.trans (le_trans ?_ (Nat.le_ceil ((X (m i))^(10*1))))
      simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 10*1)
    change ‖(auxU 1 (m i):ℝ)^(1:ℝ)‖ ≤ 1 * ‖R^(1:ℝ)‖ at hu
    rw [one_mul, Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hr₀] at hu
    rw [Nat.cast_pow, Real.log_pow]
    calc
      _ ≤ R * R := mul_le_mul hk (hl'.trans hu)
        (Real.log_nonneg (by linarith)) hr₀.le
      _ = R^(2:ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ R^z := Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)
  · have hc : (⌈R^31⌉₊:ℝ) ≤ R^32 := by
      calc
        _ ≤ R^31 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        _ ≤ R^31 * R := by nlinarith [show 1 ≤ R^31 from one_le_pow₀ hr₁]
        _ = _ := (pow_succ _ 31).symm
    have h64 : (t:ℝ) ≤ R^64 := by
      unfold t
      rw [Nat.cast_pow, show 64 = 32*2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hc _
    refine h64.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num; exact hz)
  · apply Nat.pow_le_pow_left
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (by positivity : 0 ≤ R^20)).trans
      ((pow_le_pow_right₀ hr₁ (by decide : 20 ≤ 31)).trans (Nat.le_ceil _))

#print axioms gridPrecision
#print axioms gridAux
end Q484.ReceivingFull
