import Q484.Scales.Absorption

namespace Q484.ExtensionsFull
open Filter Q484.Scales Real

theorem pointScales {M D : ℕ → ℕ} (h : PaperScale M D) (k : ℕ)
    (a E target : ℝ) :
    ∀ᶠ j in atTop,
      let m := M j
      let U := auxU k m
      let R := smoothR m
      let P := precision a m (D j)
      let X := (2:ℝ)^(P * R^E)
      let Y := (2:ℝ)^(m^10)
      X^(40*U) ≤ Y ∧ Y^10 ≤ (2:ℝ)^(m^11) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ (2:ℝ)^(-(P * R^(max E target + 2))) →
        X^(4*U)*α ≤ 1 ∧ X^(40*U)*α ≤ (2:ℝ)^(-(P * R^target)) := by
  filter_upwards [h.precision_square a (max E target + 1),
    h.m_top.eventually (eventually_ge_atTop 10),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (h.U_R k 1 one_pos).bound (by norm_num : (0:ℝ) < 1/40)] with j sq hm hr hu
  intro m U R P X Y
  have hr' : 2 ≤ R := hr
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hp : 0 ≤ P := by unfold P precision; positivity
  have hu' : 40 * (U:ℝ) ≤ R := by
    simp only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,abs_of_pos (smoothR_pos _)] at hu
    change (U:ℝ) ≤ 1/40 * R at hu
    linarith
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hpow : X^(40*U) ≤ (2:ℝ)^(P * R^(max E target + 1)) := by
    unfold X
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Real.rpow_add hr₀,Real.rpow_one]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr₁ (le_max_left E target)) hu'
        (by positivity) (by positivity)) hp
  refine ⟨hpow.trans ?_,?_,?_⟩
  · unfold Y
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    push_cast
    exact sq.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M j by omega))
      (by decide : 2 ≤ 10))
  · unfold Y
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    rw [show (11:ℕ) = 10+1 from rfl, pow_succ]
    exact Nat.mul_le_mul_left _ hm
  · intro α hα hsmall
    have ht : P * R^target ≤ P * R^(max E target + 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁
        (by linarith [le_max_right E target])) hp
    have hmul := mul_le_mul_of_nonneg_left hr'
      (show 0 ≤ P * R^(max E target + 1) by positivity)
    have result : X^(40*U)*α ≤ (2:ℝ)^(-(P * R^target)) := by
      refine (mul_le_mul hpow hsmall hα (by positivity)).trans ?_
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      rw [show max E target + 2 = max E target + 1 + 1 by ring,
        Real.rpow_add hr₀ (max E target + 1) 1, Real.rpow_one]
      linarith only [ht,hmul]
    exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX
      (show 4*U ≤ 40*U by omega)) hα).trans (result.trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact neg_nonpos.mpr (by positivity)))),result⟩

#print axioms pointScales
end Q484.ExtensionsFull
