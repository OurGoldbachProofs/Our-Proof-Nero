import Q484.MovingCompare.Assemble
import Q484.MovingCompare.Comparison

namespace Q484.MovingCompare
open Q484.Scales Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem comparison_from_realizations {F : Type} [Field F] [NumberField F]
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    [∀ n, Algebra F (K n)] [∀ n, IsScalarTower ℚ F (K n)]
    [∀ n, FiniteDimensional F (K n)] [∀ n, IsGalois F (K n)]
    [∀ n, Fintype (K n ≃ₐ[F] K n)]
    {d k : ℕ} (m : ℕ → ℕ) (D : ℕ → ℕ) (η : ℝ) (direction : Fin d → ℂ)
    (S : ∀ n, AddSubgroup ((Fin k → Fin d) → ZMod (m n ^ k)))
    (g : ∀ n, (K n ≃ₐ[F] K n) → (Matrix (Fin d) (Fin d) (ZMod (m n ^ k)))ˣ)
    (hη : 0 < η) (hd : 0 < d) (hk : 0 < k) (scale : PaperScale m D) (C : ℝ)
    (h : ∀ᶠ n in atTop,
      let event := boxed (m := m n) (S n) (g n) direction (D n) η
      (badSet event).Nonempty →
      Nonempty (Realization event (auxU k (m n)) ((m n : ℝ) * smoothR (m n)^C)
        (precision (exponent d k) (m n) (D n)))) :
    ∀ᶠ n in atTop,
      ((univ.filter (fun γ : K n ≃ₐ[F] K n =>
        γ ≠ 1 ∧ moving (m := m n) (S n) (g n) direction (D n) η γ)).card : ℝ) <
        (D n : ℝ) ^ (-exponent d k) * (Module.finrank ℚ (K n) : ℝ) := by
  have ha : 0 < exponent d k := by unfold exponent; positivity
  filter_upwards [h, moving_cost_profile scale hk ha C,
    scale.D_top.eventually (eventually_ge_atTop 1)] with n hn cost hDn'
  have hDn : (1 : ℝ) ≤ D n := by exact_mod_cast hDn'
  let event := boxed (m := m n) (S n) (g n) direction (D n) η
  have upper : ((badSet event).card : ℝ) <
      (D n : ℝ)^(-exponent d k) * (Module.finrank ℚ (K n) : ℝ) := by
    by_cases he : (badSet event).Nonempty
    · obtain ⟨R⟩ := hn he
      exact NodeData.upper _ _ (Classical.choice (R.build cost he))
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
      exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hDn) _)
        (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K n))
  refine lt_of_le_of_lt ?_ upper
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro γ hγ
  obtain ⟨hu, hne, W, hw, hdist⟩ := Finset.mem_filter.mp hγ
  refine Finset.mem_filter.mpr ⟨hu, hne, W, hw, gain hDn hη.le hw, ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-2 * ((m n : ℝ) * (D n : ℝ) ^ (2 * exponent d k))) := by
    positivity
  obtain ⟨z,hz,he⟩ := (Metric.infDist_lt_iff ⟨0,(complexSpace W).zero_mem⟩).mp
    (hdist.trans_lt (show _ < 2 * (2 : ℝ) ^ (-2 * ((m n : ℝ) * (D n : ℝ) ^ (2 * exponent d k))) by
      linarith only [hpos]))
  exact ⟨z,hz,by rwa [dist_eq_norm] at he⟩

end
end Q484.MovingCompare





