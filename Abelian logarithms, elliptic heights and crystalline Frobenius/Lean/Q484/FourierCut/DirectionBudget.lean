import Q484.FourierCut.Scale

namespace Q484.FourierCut
open Filter Q484.Scales

variable {m D : ℕ → ℕ} {d : ℕ}

theorem polynomial_direction_budget (h : PaperScale m D)
    (v : ℕ → Fin d → Fin d → ℂ) {C : ℝ} {e : ℕ}
    (hv : ∀ᶠ i in atTop, ∀ j r, ‖v i j r‖ ≤ C * (m i : ℝ) ^ e) :
    ∀ᶠ i in atTop, ∃ K : ℝ, 1 ≤ K ∧ K ≤ (m i : ℝ) ^ (e + 1) ∧
      2 * Real.pi ≤ K ∧ ∀ j, (∑ r, ‖v i j r‖) * (2 * Real.pi) ≤ K := by
  have ht : Tendsto (fun i => (m i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.m_top
  filter_upwards [hv, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2 * Real.pi)),
    ht.eventually (eventually_ge_atTop ((d : ℝ) * C * (2 * Real.pi)))]
    with i hi hm hp hc
  have he : 1 ≤ (m i : ℝ) ^ e := one_le_pow₀ hm
  refine ⟨(m i : ℝ) ^ (e + 1), one_le_pow₀ hm, le_rfl, ?_, ?_⟩
  · rw [pow_succ]
    exact hp.trans (le_mul_of_one_le_left (by positivity) he)
  intro j
  calc
    _ ≤ (∑ _r : Fin d, C * (m i : ℝ) ^ e) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun r _ => hi j r) (by positivity)
    _ = (m i : ℝ) ^ e * (d * C * (2 * Real.pi)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem fixed_direction_budget (h : PaperScale m D) (v : Fin d → Fin d → ℂ) :
    ∀ᶠ i in atTop, ∃ K : ℝ, 1 ≤ K ∧ K ≤ (m i : ℝ) ^ 1 ∧
      2 * Real.pi ≤ K ∧ ∀ j, (∑ r, ‖v j r‖) * (2 * Real.pi) ≤ K := by
  apply polynomial_direction_budget h (fun _ => v) (C := ‖v‖) (e := 0)
  exact Eventually.of_forall fun i j r => by
    simpa using (norm_le_pi_norm (v j) r).trans (norm_le_pi_norm v j)

end Q484.FourierCut
