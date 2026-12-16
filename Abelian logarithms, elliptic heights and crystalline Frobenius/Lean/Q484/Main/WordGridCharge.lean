import Q484.Scales.Absorption

namespace Q484.Main
open Filter Q484.Scales Real

theorem word_grid_charge {m D : ℕ → ℕ} (scale : PaperScale m D)
    (k : ℕ) (a : ℝ) {c f : ℝ} (hf : c+1 ≤ f) :
    ∀ᶠ i in atTop,
      let P := precision a (m i) (D i)
      let R := smoothR (m i)
      let h := P*R^c
      let d := ⌊h⌋₊
      h ≤ P*R^f*log 2 ∧ (d:ℝ) ≤ P*R^f ∧
      0 ≤ (2:ℝ)^h ∧ (2:ℝ)^h ≤ 2^(P*R^f) ∧
      ∀ n : ℕ, n+1 ≤ auxU k (m i) → (n+2)*d ≤ m i^2 := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [scale.precision_square a (c+1), (smooth_top.comp scale.m_top).eventually
    (eventually_ge_atTop (max 2 (1/log 2))),
    (scale.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1/2 by norm_num)] with i hsq hR hU
  intro P R h d
  have hr : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hr' : 0 < R := by linarith
  have hp : 0 ≤ P := by unfold P precision; positivity
  have hh : 0 ≤ h := mul_nonneg hp (Real.rpow_nonneg hr'.le _)
  have hmul : h*R = P*R^(c+1) := by rw [Real.rpow_add hr', Real.rpow_one, ← mul_assoc]
  have hcost : h*R ≤ P*R^f := hmul.le.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hf) hp)
  have hle := (le_mul_of_one_le_right hh (show 1 ≤ R by linarith)).trans hcost
  refine ⟨?_, (Nat.floor_le hh).trans hle, Real.rpow_nonneg (by norm_num) _,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle, ?_⟩
  · have hr₁ : 1 ≤ R*log 2 := (div_le_iff₀ hl).mp ((le_max_right _ _).trans hR)
    apply le_trans _ (mul_le_mul_of_nonneg_right hcost hl.le)
    rw [mul_assoc]
    exact le_mul_of_one_le_right hh hr₁
  intro n hn
  have hu : (auxU k (m i):ℝ) ≤ (1/2:ℝ)*R := by
    change ‖(auxU k (m i):ℝ)^(1:ℝ)‖ ≤ (1/2:ℝ)*‖R^(1:ℝ)‖ at hU
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg hr'.le] using hU
  have hn' : (n:ℝ)+1 ≤ auxU k (m i) := by exact_mod_cast hn
  have hn₂ : ((n+2:ℕ):ℝ) ≤ R := by push_cast; linarith
  have hg := mul_le_mul hn₂ (show (d:ℝ) ≤ h from Nat.floor_le hh) (Nat.cast_nonneg _) hr'.le
  rw [mul_comm R, hmul] at hg
  exact_mod_cast hg.trans hsq

end Q484.Main
