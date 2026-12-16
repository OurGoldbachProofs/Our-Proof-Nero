import Q484.Upper.NodeSelectionScale

namespace Q484.PositiveSection
open Q484.Compression Q484.Scales Q484.Upper Filter Asymptotics
open scoped Classical

theorem movingPaperCard {m D : ℕ → ℕ} (scale : PaperScale m D) (k d : ℕ)
    (p : ℝ) (hp : 2 ≤ p) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)^p
      let β := Fin ⌈X (m i)^3⌉₊
      (Fintype.card (Fin k × β) : ℝ) ≤ R ∧
      (Fintype.card ↥(allSelections (Fin k) (β × Fin d)) : ℝ) ≤ Real.exp R := by
  have hpos : 0 < p := by linarith
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    ((scale.U_R 1 1 hpos).const_mul_left (k : ℝ)).bound (by norm_num : (0 : ℝ) < 1),
    nodeSelectionScale scale (Fin d) k hpos hpos] with i hm hu hs
  intro R β
  have hx : 1 ≤ X (m i) := by
    rw [X, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hh : ⌈X (m i)^3⌉₊ ≤ auxU 1 (m i) :=
    Nat.ceil_mono (pow_le_pow_right₀ hx (by norm_num : 3 ≤ 10*1))
  have hr := smoothR_pos (m i)
  rw [one_mul, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hu
  constructor
  · unfold β
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (Nat.cast_nonneg k)).trans hu
  · exact hs.1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R))

end Q484.PositiveSection
#print axioms Q484.PositiveSection.movingPaperCard
