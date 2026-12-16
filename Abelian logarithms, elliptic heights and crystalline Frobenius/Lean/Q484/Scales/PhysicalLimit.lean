import Q484.Scales.Paper
import Q484.Scales.CriterionBudget

namespace Q484.Scales
open Filter

theorem PaperScale.physical_limit {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, let U := auxU k (m i);
      1024 ≤ U ∧ U^500 ≤ m i ∧ (m i)^20 ≤ 2^U := by
  have hu := ((h.U_R k ((500 : ℕ) : ℝ) zero_lt_one).trans
    (h.R_D 1 zero_lt_one)).trans (h.D_m 1 zero_lt_one)
  filter_upwards [((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1024),
    hu.def zero_lt_one, h.m_top.eventually (grid_size hk 20)] with i hlo hi hg
  refine ⟨hlo, ?_, hg⟩
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (auxU k (m i) : ℝ)^500),
    Nat.abs_cast, one_mul] at hi
  exact_mod_cast hi

end Q484.Scales
