import Q484.PositiveSection.LetterDirection

namespace Q484.PositiveSection
open Q484.Readout Matrix

theorem letterFrequency {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (period : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ))
    (u : (Fin d → ℂ) →ₗ[ℂ] (I → ℂ)) (l : ℕ) (F : ℝ) (hF : 1 ≤ F) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (i : Fin l) (p : Option I → I → Fin l)
      (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (m : Option I → I → ℤ) (δ : ℂ) (L₀ L : ℝ),
      (∀ a y, H a (periodMatrix period t *ᵥ y) =
        2 * Real.pi * Complex.I * ∑ k, (m a k : ℂ) * y k) →
      ‖δ‖ ≤ L₀ → (∀ a k, ‖(m a k : ℂ)‖ ≤ L₀) → 1 ≤ L₀ → L₀ ≤ F * L →
      L₀ ≤ G * L ∧
      (∑ a, ∑ k, ‖(H a).comp ((period.trans t).toLinearMap.comp u) (Pi.single k 1)‖) ≤ G * L ∧
      ‖δ‖ ≤ G * L ∧
      2 * ‖δ‖ + (∑ j, ‖characterDirection H δ i p (Pi.single j 1)‖) ≤ G * L := by
  obtain ⟨C,hC,hdir⟩ := letterDirectionUniform period t l
  let B := ∑ _a : Option I, ∑ k : Fin d, ‖(2 * Real.pi * Complex.I : ℂ)‖ *
    ∑ j, ‖u (Pi.single k 1) j‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : 1 ≤ 1 + B + C := by linarith
  refine ⟨(1 + B + C) * F, one_le_mul_of_one_le_of_one_le hh hF, ?_⟩
  intro i p H m δ L₀ L hp hδ hm hL₀ hL
  have hdom {x : ℝ} (hx : x ≤ 1 + B + C) : x * L₀ ≤ (1 + B + C) * F * L := by
    rw [mul_assoc]
    exact mul_le_mul hx hL (zero_le_one.trans hL₀) (zero_le_one.trans hh)
  have h₀ := hdom hh
  rw [one_mul] at h₀
  exact ⟨h₀, (fibreLinear_mass period t u H m hp hm).trans (hdom (x := B) (by linarith)),
    hδ.trans h₀, (hdir i p H m δ L₀ hp hδ hm).trans (hdom (by linarith))⟩

end Q484.PositiveSection
