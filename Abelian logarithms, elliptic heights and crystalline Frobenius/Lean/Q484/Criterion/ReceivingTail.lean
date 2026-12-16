import Q484.Readout.PairedCoordinates

namespace Q484.Criterion
open Q484.Readout

variable {F L I J : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [Algebra L ℂ] [Fintype I] [Fintype J]

/-- Archimedean sums in ReceivingObstruction.models. Only extensions over
the fixed embedding of L need a good-place entry bound. -/
theorem receivingTail [DecidablePred (pairedProlongation (F := F) L)]
    (X : I → J → F) (t paths : ℕ) (err B C scale radius β η : ℝ)
    (herr : 0 ≤ err) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (bad : ∀ τ : F →ₐ[ℚ] ℂ, ¬ pairedProlongation L τ → ∀ i j, ‖τ (X i j)‖ ≤ B)
    (good : ∀ φ : F →ₐ[L] ℂ, ∀ i j, ‖φ (X i j)‖ ≤ C)
    (hbad : ((Finset.univ.filter (fun τ : F →ₐ[ℚ] ℂ => ¬ pairedProlongation L τ)).card : ℝ) *
      (Real.sqrt paths * B ^ t) ≤ (2 : ℝ) ^ (scale * radius ^ (β - 1)))
    (hgood : ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt paths * (t * err * (C + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(scale * radius ^ η) + 2 * scale * radius ^ (β - 1))) :
    (∑ τ ∈ Finset.univ.filter (fun τ : F →ₐ[ℚ] ℂ => ¬ pairedProlongation L τ),
      Real.sqrt paths * ‖embeddedCoordinates X τ‖ ^ t) ≤
        (2 : ℝ) ^ (scale * radius ^ (β - 1)) ∧
    (∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
      Real.sqrt paths * (t * err * (‖embeddedCoordinates X τ‖ + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(scale * radius ^ η) + 2 * scale * radius ^ (β - 1)) := by
  have bound {α : Type} (s : Finset α) (f : α → ℝ) (b : ℝ) (h : ∀ i ∈ s, f i ≤ b) :
      ∑ i ∈ s, f i ≤ (s.card : ℝ) * b := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h
  constructor
  · refine le_trans (bound _ _ (Real.sqrt paths * B ^ t) ?_) ?_
    · intro τ hτ
      have hn : ‖embeddedCoordinates X τ‖ ≤ B :=
        (pi_norm_le_iff_of_nonneg hB).mpr (fun ij => bad τ (Finset.mem_filter.mp hτ).2 ij.1 ij.2)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn t)
        (Real.sqrt_nonneg _)
    · exact hbad
  · refine le_trans (bound _ _ (Real.sqrt paths * (t * err * (C + 1) ^ t)) ?_) ?_
    · intro τ hτ
      have hn : ‖embeddedCoordinates X τ‖ ≤ C := by
        apply (pi_norm_le_iff_of_nonneg hC).mpr
        rintro ⟨i,j⟩
        obtain ⟨φ, rfl | rfl⟩ := (Finset.mem_filter.mp hτ).2
        · exact good φ i j
        · change ‖star (φ (X i j))‖ ≤ C
          rw [norm_star]
          exact good φ i j
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add hn (le_refl (1 : ℝ))) t)
        (mul_nonneg (Nat.cast_nonneg _) herr)) (Real.sqrt_nonneg _)
    · exact hgood

end Q484.Criterion

