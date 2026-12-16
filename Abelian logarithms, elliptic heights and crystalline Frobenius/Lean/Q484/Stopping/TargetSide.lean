import Q484.Scales.Paper
import Q484.Tensor.Sides

namespace Q484.Stopping
open Q484.Scales Q484.Tensor Filter

theorem target_side {m D : ℕ → ℕ} (h : PaperScale m D) (a : ℝ) (k : ℕ) :
    ∀ᶠ i in atTop, ∀ {w : ℕ} (v : Fin w → ℝ), (∀ j, v j ≤ (D i:ℝ)) →
      ∀ j, sideMultiplier v (D i) (2*a*k) (1/2) j ≤ m i := by
  filter_upwards [h.D_top.eventually (eventually_ge_atTop 1),
    (h.D_m (1 + (2*a*k + 1)) zero_lt_one).def zero_lt_one] with i hi hm
  have hd : (1:ℝ) ≤ D i := by exact_mod_cast hi
  have hp : (0:ℝ) < D i := zero_lt_one.trans_le hd
  have hpow : (D i:ℝ)^(1 + (2*a*k + 1)) ≤ (m i:ℝ) := by
    rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hp _), Nat.abs_cast] at hm
    exact hm
  intro w v hv j
  have hw : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w from Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt))
  have he : (1/2:ℝ) / (2 * w) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : (0:ℝ) < 2 * w)).mpr
    linarith
  apply Nat.ceil_le.mpr
  refine (mul_le_mul_of_nonneg_right (hv j) (Real.rpow_nonneg hp.le _)).trans ?_
  rw [Real.rpow_add hp, Real.rpow_one] at hpow
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hd (add_le_add le_rfl he)) hp.le).trans hpow

end Q484.Stopping
