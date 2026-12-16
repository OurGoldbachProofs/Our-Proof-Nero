import Q484.Spectral.SweepChecks

namespace Q484.Spectral
open scoped Classical

variable {I C O L : Type*} [Fintype C] [Fintype L]
  (valid : I → C → Prop) (output : I → C → O) (sign : I → C → L → Bool)

/-- Sum over internal configurations with the given boundary words. -/
noncomputable def sweepCoefficient (i : I) (o : O) : ℂ :=
  ∑ c, if valid i c ∧ output i c = o then
    ∏ l, if sign i c l then (-1 : ℂ) else 1 else 0

variable (unique : ∀ i, ∃! c, valid i c)
include unique

theorem sweepCoefficient_eq (i : I) (c : C) (hc : valid i c) (o : O) :
    sweepCoefficient valid output sign i o =
      if output i c = o then (∏ l, if sign i c l then (-1 : ℂ) else 1) else 0 := by
  unfold sweepCoefficient
  rw [Finset.sum_eq_single c]
  · simp only [hc, true_and]
  · intro b _ hbc
    exact if_neg (fun h => hbc ((unique i).unique h.1 hc))
  · simp

theorem sweepCoefficient_norm (i : I) (c : C) (hc : valid i c) (o : O) :
    ‖sweepCoefficient valid output sign i o‖ =
      if output i c = o then (1 : ℝ) else 0 := by
  rw [sweepCoefficient_eq valid output sign unique i c hc o]
  split
  · rw [norm_prod]
    apply Finset.prod_eq_one
    intro l _
    split <;> simp
  · exact norm_zero

theorem sweepCoefficient_ne_zero (i : I) (c : C) (hc : valid i c) (o : O) :
    sweepCoefficient valid output sign i o ≠ 0 ↔ output i c = o := by
  rw [← norm_ne_zero_iff, sweepCoefficient_norm valid output sign unique i c hc o]
  by_cases h : output i c = o <;> simp [h]

/-- Appendix B. Projection to the input word is a bijection on support,
even if several input words induce the same output word. -/
noncomputable def sweepSupportEquiv :
    {p : I × O // sweepCoefficient valid output sign p.1 p.2 ≠ 0} ≃ I := by
  refine Equiv.ofBijective (fun p => p.val.1) ⟨?_, ?_⟩
  · rintro ⟨⟨i, o⟩, ho⟩ ⟨⟨j, p⟩, hp⟩ hij
    change i = j at hij
    subst j
    obtain ⟨c, hc, _⟩ := unique i
    have h := sweepCoefficient_ne_zero valid output sign unique i c hc
    have hop := ((h o).mp ho).symm.trans ((h p).mp hp)
    subst p
    rfl
  · intro i
    obtain ⟨c, hc, _⟩ := unique i
    exact ⟨⟨(i, output i c),
      (sweepCoefficient_ne_zero valid output sign unique i c hc _).mpr rfl⟩, rfl⟩

end Q484.Spectral
