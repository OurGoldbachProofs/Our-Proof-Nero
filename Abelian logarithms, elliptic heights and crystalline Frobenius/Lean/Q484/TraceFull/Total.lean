import Q484.Quant.DiscError

namespace Q484.TraceFull
open Q484.Quant Q484.Scales Filter

/-- A finite test for the trace error. The sample space can be arbitrary. -/
theorem totalDiscExplicit {L V : Type*} [Fintype L] (places : Finset V)
    {p r b c d u a : ℝ} (hp : 0 ≤ p) (hr : 8 ≤ r)
    (hc : 0 ≤ c) (hd : b + c + 3 < d)
    (hn : (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ a)
    (hs : a + 1 + u ^ 390 ≤ p * r ^ b / 2) :
    (∑ _v ∈ places, ∑ _i : L, discTraceError p r b c d) ≤ (2 : ℝ) ^ (-(u ^ 390)) := by
  have he := disc_error_point hp hr hc hd
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul hn he (by unfold discTraceError; positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])

theorem totalDiscError {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : b + c + 3 < d) :
    ∀ᶠ n in atTop, ∀ p : ℝ, (m n : ℝ) ≤ p →
      ∀ (L V : Type*) [Fintype L] (places : Finset V),
      (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ (a * (auxU k (m n) : ℝ)) →
      (∑ _v ∈ places, ∑ _i : L, discTraceError p (smoothR (m n)) b c d) ≤
        (2 : ℝ) ^ (-((auxU k (m n) : ℝ) ^ 390)) := by
  have hr := smooth_top.comp h.m_top
  have hu := ((h.U_R k 390 one_pos).trans
    ((h.R_D 1 one_pos).trans (h.D_m 1 one_pos))).bound one_pos
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    hr.eventually (eventually_ge_atTop 8), hu,
    ((tendsto_rpow_atTop hb).comp hr).eventually
      (eventually_ge_atTop (2 * (a + 2)))] with n hm hR hU hg
  intro p hp L V _ places hn
  have hm1 : 1 ≤ (m n : ℝ) := by exact_mod_cast hm
  have hp0 : 0 ≤ p := by linarith
  change 8 ≤ smoothR (m n) at hR
  change 2 * (a + 2) ≤ smoothR (m n) ^ b at hg
  have hu' : (auxU k (m n) : ℝ) ^ 390 ≤ (m n : ℝ) := by
    change ‖(auxU k (m n) : ℝ) ^ (390 : ℝ)‖ ≤ 1 * ‖(m n : ℝ) ^ (1 : ℝ)‖ at hU
    rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m n)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m n))) _)] at hU
    rw [← Real.rpow_natCast, show ((390 : ℕ) : ℝ) = 390 by norm_num]
    exact hU
  have hum : (auxU k (m n) : ℝ) ≤ (m n : ℝ) := by
    by_cases hh : (auxU k (m n) : ℝ) ≤ 1
    · exact hh.trans hm1
    · exact (le_self_pow₀ (le_of_not_ge hh) (by decide : (390 : ℕ) ≠ 0)).trans hu'
  refine totalDiscExplicit (L := L) places hp0 hR hc hd hn ?_
  have hcost := mul_le_mul hp hg (by positivity) hp0
  linarith only [mul_le_mul_of_nonneg_left hum ha, hu', hm1, hcost]

end Q484.TraceFull
