import Q484.Scales.Paper

namespace Q484.Scales
open Filter

theorem PaperScale.coordinate_initial {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) {C T : ℝ} (hT : C+1 < T) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let W := (m i:ℝ)*smoothR (m i)^(C+1)
      let R := smoothR (m i)
      ∀ δ : ℝ, δ ≤ (2:ℝ)^(-(m i:ℝ)*R^T) → δ ≤ (2:ℝ)^(-16*(U:ℝ)*W) := by
  filter_upwards [(h.U_R k 1 (sub_pos.mpr hT)).def
    (show (0:ℝ) < 1/16 by norm_num)] with i hi
  intro U W R δ hδ
  have hr : 0 < R := smoothR_pos _
  have hu : (U:ℝ) ≤ 1/16*R^(T-(C+1)) := by
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos _) _)] at hi
    exact hi
  have hs : 16*(U:ℝ)*R^(C+1) ≤ R^T := by
    calc
      _ ≤ R^(T-(C+1))*R^(C+1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hr _).le
      _ = _ := by rw [← Real.rpow_add hr, sub_add_cancel]
  apply hδ.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change -(m i:ℝ)*R^T ≤ -16*(U:ℝ)*((m i:ℝ)*R^(C+1))
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (m i))]

theorem PaperScale.coordinate_charge_scale {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ i in atTop, 16*(auxU k (m i):ℝ)^501 ≤ smoothR (m i) := by
  filter_upwards [(h.U_R k ((501:ℕ):ℝ) zero_lt_one).def
    (show (0:ℝ) < 1/16 by norm_num)] with i hi
  rw [Real.rpow_one, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at hi
  linarith only [hi]

end Q484.Scales
