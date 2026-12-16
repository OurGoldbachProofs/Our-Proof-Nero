import Q484.TraceNext.Strong

namespace Q484.TraceNext
open Q484.Scales Filter

/-- Directly discharge the three-error precision premise of orbit_chain,
including a polynomial prefactor on the separating direction. -/
theorem strongLoss {M D : ℕ → ℕ} (h : PaperScale M D)
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (target : ℝ) (e : ℕ) (C : ℝ) :
    ∀ᶠ j in atTop,
      let m := (M j : ℝ)
      let R := smoothR (M j)
      let P := precision a (M j) (D j)
      let T := max E target + 2
      ∀ (x y z loss : ℝ), loss ≤ P * R^E →
        x ≤ (2 : ℝ)^(-(P*R^(T+1))) → y ≤ C * m^e * (2 : ℝ)^(-2*m^3) →
        z ≤ (2 : ℝ)^(-(P*R^(T+1))) →
        (x + y + z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-(P*R^target)) := by
  filter_upwards [strongTransfer h ha hE target,
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop C),
    h.m_top.eventually (eventually_ge_atTop (e+1)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j run hC he hr
  intro m R P T x y z loss hl hx hy hz
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ M j by omega)
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hc : C * m^e ≤ (2 : ℝ)^(m^2) := by
    have hb : m ≤ (2 : ℝ)^m := by
      unfold m
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := M j)).le
    calc
      _ ≤ m * m^e := mul_le_mul_of_nonneg_right (show C ≤ m from hC) (pow_nonneg hm0 _)
      _ = m^(e+1) := (pow_succ' m e).symm
      _ ≤ ((2 : ℝ)^m)^(e+1) := pow_le_pow_left₀ hm0 hb _
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), sq m]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact mul_le_mul_of_nonneg_left (by unfold m; exact_mod_cast he) hm0
  have hy' : y ≤ (2 : ℝ)^(-(m^3)) := by
    refine hy.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [pow_le_pow_right₀ hm (show 2 ≤ 3 by decide)])
  have hr1 : 1 ≤ R := hr
  have hp : 0 ≤ P := by unfold P precision; positivity
  have hmultip : 1 ≤ (2 : ℝ)^(P*R^E) := Real.one_le_rpow (by norm_num)
    (mul_nonneg hp (Real.rpow_nonneg (zero_le_one.trans hr1) _))
  have hxy := run ((2:ℝ)^(-(P*R^(T+1)))) ((2:ℝ)^(-(m^3))) le_rfl le_rfl
  have hh := (le_mul_of_one_le_left (by positivity :
    0 ≤ (2:ℝ)^(-(P*R^(T+1))) + (2:ℝ)^(-(m^3))) hmultip).trans hxy.2.1
  have h₁ := (le_add_of_nonneg_right (by positivity : 0 ≤ (2:ℝ)^(-(m^3)))).trans hh
  have h₂ := (le_add_of_nonneg_left (by positivity : 0 ≤ (2:ℝ)^(-(P*R^(T+1))))).trans hh
  exact hxy.2.2 x y z loss (hx.trans h₁) (hy'.trans h₂) (hz.trans h₁) hl

end Q484.TraceNext
