import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget

namespace Q484.TraceFull
open Q484.Scales Filter

/-- A common symbol radius for the trace multipliers and the model.
One extra polynomial degree covers the additive rounding allowance. -/
theorem asymSymbols {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a β η : ℝ) (C : ℕ) :
    ∃ E : ℕ, ∀ᶠ i in atTop,
      let r : ℕ := 2 ^ auxU k (m i)
      let B := (2 : ℝ)^(m i ^ E)
      1 ≤ B ∧
      (2 : ℝ)^(precision a (m i) (D i) * smoothR (m i)^(β + η + 2)) +
        2 / (2 : ℝ)^r ≤ B ∧
      (2 : ℝ)^(precision a (m i) (D i) * smoothR (m i)^(β + η + 2)) ≤ 2^r ∧
      1 + 2 / (2 : ℝ)^r ≤ B ∧
      ∀ budget : ℝ, budget ≤ (2 : ℝ)^(m i ^ C) →
        budget + 2 / (2 : ℝ)^r ≤ B ∧ budget ≤ 2^r := by
  let d := max 2 C
  refine ⟨d + 1, ?_⟩
  filter_upwards [h.precision_square a (β + η + 2),
    h.m_top.eventually (eventually_ge_atTop 2), h.m_top.eventually (grid_size hk d)]
    with i hp hm hr
  intro r B
  have hm1 : 1 ≤ m i := by omega
  have hr1 : 1 ≤ r := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  have hround : 2 / (2 : ℝ)^r ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
  have hone : 1 ≤ (2 : ℝ)^(m i ^ d) := one_le_pow₀ (by norm_num)
  have hpad : (2 : ℝ)^(m i ^ d) + 2 / (2 : ℝ)^r ≤ B := by
    calc
      _ ≤ (2 : ℝ)^(m i ^ d) * 2 := by linarith only [hround, hone]
      _ = (2 : ℝ)^(m i ^ d + 1) := (pow_succ _ _).symm
      _ ≤ B := pow_le_pow_right₀ (by norm_num) (grid_degree_succ hm le_rfl)
  have hlarge : (2 : ℝ)^(m i ^ d) ≤ 2 ^ r :=
    pow_le_pow_right₀ (by norm_num) hr
  have htrace : (2 : ℝ)^(precision a (m i) (D i) * smoothR (m i)^(β + η + 2)) ≤
      (2 : ℝ)^(m i ^ d) := by
    rw [← Real.rpow_natCast (2 : ℝ) (m i ^ d), Nat.cast_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hp.trans (pow_le_pow_right₀ (by exact_mod_cast hm1) (le_max_left 2 C)))
  refine ⟨one_le_pow₀ (by norm_num), (add_le_add htrace le_rfl).trans hpad,
    htrace.trans hlarge, (add_le_add hone le_rfl).trans hpad, ?_⟩
  intro budget hb
  have hb' := hb.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (pow_le_pow_right₀ hm1 (le_max_right 2 C)))
  exact ⟨(add_le_add hb' le_rfl).trans hpad, hb'.trans hlarge⟩

end Q484.TraceFull

