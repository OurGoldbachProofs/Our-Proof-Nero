import Q484.PositiveSection.MovingDirection
import Q484.Stopping.TargetSample

namespace Q484.PositiveSection
open Q484.General MvPolynomial Q484.Criterion Q484.Readout Q484.Main Q484.Tensor Q484.Stopping NumberField
open scoped Classical

theorem movingTarget {n : ℕ} (k : ℕ) (s : Finset (Fin n → ℤ)) (f : MvPolynomial (Fin n) ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (F : Type) [Field F] [NumberField F], ∀ a ∈ s, ∀ (β : Type) [Fintype β] [DecidableEq β],
    ∀ {d : ℕ} (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n)),
    let w := movingDirection β (jetCoefficients F k a f ∘ targetWord k h)
    (∀ i j m, (c : F) * (w i j).coeff m ∈ (integralClosure ℤ F).toSubring) ∧
    (∀ i j, (w i j).totalDegree ≤ jetStationDegree k a f) ∧
    ∀ (τ : F →+* ℂ) i j m, ‖τ ((w i j).coeff m)‖ ≤ B := by
  obtain ⟨c,hc,B,hB,run⟩ := movingDirectionBounds k s f
  refine ⟨c,hc,B,hB,?_⟩
  intro F _ _ a ha β _ _ d h w
  have aux : ∀ i j, (w i j).totalDegree ≤ jetStationDegree k a f ∧
      ∀ m, (c : F) * (w i j).coeff m ∈ (integralClosure ℤ F).toSubring ∧
        ∀ τ : F →+* ℂ, ‖τ ((w i j).coeff m)‖ ≤ B := by
    refine movingDirectionEntry β (jetCoefficients F k a f ∘ targetWord k h)
      (fun p => p.totalDegree ≤ jetStationDegree k a f ∧
       ∀ m, (c : F) * p.coeff m ∈ (integralClosure ℤ F).toSubring ∧
         ∀ τ : F →+* ℂ, ‖τ (p.coeff m)‖ ≤ B) ?_ ?_ (fun t => run F a ha (targetWord k h t))
    · simp [zero_le_one.trans hB]
    · refine ⟨by simp, fun m => ?_⟩
      rw [coeff_one]
      split <;> simp [hB, zero_le_one.trans hB]
  exact ⟨fun i j m => ((aux i j).2 m).1,fun i j => (aux i j).1,
    fun τ i j m => ((aux i j).2 m).2 τ⟩

#print axioms movingTarget
end Q484.PositiveSection

