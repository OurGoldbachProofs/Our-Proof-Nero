import Q484.Scales.Paper
import Q484.MovingCompare.Spaces

namespace Q484.Scales.PaperScale
open Filter

theorem comp {m D R : ℕ → ℕ} (scale : PaperScale m D) (hR : Tendsto R atTop atTop) :
    PaperScale (fun r => m (R r)) (fun r => D (R r)) :=
  ⟨scale.m_top.comp hR, scale.D_top.comp hR,
    scale.log_R.comp_tendsto hR, scale.log_D.comp_tendsto hR⟩

end Q484.Scales.PaperScale

namespace Q484.OneEquation
open Filter Q484.Scales Q484.MovingCompare

theorem cutScale {m D : ℕ → ℕ} (scale : PaperScale m D) (d k : ℕ) (t : ℝ) :
    ∀ᶠ r in atTop, ((2 : ℝ)^((m r)^3))⁻¹ ≤
      (2 : ℝ)^(-(((m r : ℝ)*(D r : ℝ)^(2*exponent d k))*smoothR (m r)^t)) := by
  filter_upwards [(scale.D_m (2 * exponent d k) zero_lt_one).bound zero_lt_one,
    ((scale.R_D t zero_lt_one).trans (scale.D_m 1 zero_lt_one)).bound zero_lt_one]
    with r hD hR
  have hpos := (smoothR_pos (m r)).le
  simp only [Real.rpow_one, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) _) _),
    abs_of_nonneg (Real.rpow_nonneg hpos _)] at hD hR
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_pow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  apply neg_le_neg
  calc
    _ ≤ (m r : ℝ) * (m r : ℝ) * (m r : ℝ) := by gcongr
    _ = _ := by ring

#print axioms cutScale
#print axioms Q484.Scales.PaperScale.comp
end Q484.OneEquation
