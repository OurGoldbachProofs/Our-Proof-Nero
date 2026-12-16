import Q484.Scales.Paper

namespace Q484.Tensor
open Q484.Scales Filter Real

theorem capacity_limits {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, let m := seq j; let D := deg j;
      2 ≤ D ∧ D ≤ m ∧ 1 ≤ ⌈(X m)^3⌉₊ ∧ jetOrder m + 1 ≤ m^2 ∧
        log (smoothR m) ≤ ε*log D ∧ 1+7*log 2 ≤ ε*log D := by
  have htop : Tendsto (fun j => log (deg j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp scale.D_top)
  filter_upwards [scale.D_top.eventually (eventually_ge_atTop 2),
    (scale.D_m 1 (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num),
    (scale.R_D ((40:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def
      (show (0:ℝ) < 1/2 by norm_num), scale.log_R.bound hε,
    htop.eventually (eventually_ge_atTop ((1+7*log 2)/ε))] with j hd hm hr hl hc
  have hp := smoothR_pos (seq j)
  simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul] at hm
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
    abs_of_pos (pow_pos hp 40)] at hr
  have hd' : deg j ≤ seq j := by exact_mod_cast hm
  have hm' : (2:ℝ) ≤ seq j := by exact_mod_cast hd.trans hd'
  have hpos := Real.log_pos (show (1:ℝ) < seq j by linarith)
  have hx : 0 < X (seq j) := div_pos hpos (Real.log_pos (by norm_num))
  refine ⟨hd, hd', Nat.ceil_pos.mpr (pow_pos hx 3), ?_, ?_, ?_⟩
  · have hj : (jetOrder (seq j):ℝ) < (seq j:ℝ)^2 := by
      have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ (seq j:ℝ) * smoothR (seq j)^40)
      unfold jetOrder
      have hbound := mul_le_mul_of_nonneg_left (hr.trans
        (mul_le_mul_of_nonneg_left hm (by norm_num))) (Nat.cast_nonneg (α := ℝ) (seq j))
      nlinarith
    exact (show jetOrder (seq j) < seq j ^ 2 by exact_mod_cast hj)
  · have hD : (1:ℝ) ≤ deg j := by exact_mod_cast (show 1 ≤ deg j by omega)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD)] at hl
    exact (le_abs_self _).trans hl
  · exact (div_le_iff₀ hε).mp hc |>.trans_eq (mul_comm _ _)

end Q484.Tensor
