import Q484.PositiveSection.LetterIdealSizeTensor

namespace Q484.PositiveSection
open Q484.Readout Q484.Smooth Q484.Arch Q484.Scales Filter
open scoped Fin.CommRing

set_option maxHeartbeats 1200000 in
theorem letterIdealSizeFamily {n d d₀ : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (hd : 42 ≤ d₀) :
    ∀ᶠ m : ℕ in atTop, ∃ B : ℝ, 1 ≤ B ∧
      B + 1 ≤ (2 : ℝ)^((m : ℝ)*smoothR m^(d₀-4)) ∧
      (∀ s : ℕ, s ≤ ⌈smoothR m⌉₊^2 → 1 ≤ B^s ∧
        B^s + 1 ≤ (2 : ℝ)^((m : ℝ)*smoothR m^(d₀-1))) ∧
      ∀ {N : ℕ} [NeZero N] (b : Fin d → ℤ), (∀ i, (b i).natAbs ≤ m) →
      ∀ {Y : Type} (S : Finset (Fin d → ℕ)) (idx : Y ≃ FullGrid (Fin n) N × ↥S)
      (p : Equiv.Perm (FullGrid (Fin n) N))
      (u : FullGrid (Fin n) N → FullGrid (Fin n) N) (i j : Y),
      ‖shiftedJet S idx p (fun x => physicalJet h period t mark b (u x)) i j‖ ≤ B := by
  obtain ⟨C,hC,hb⟩ := letterIdealSize h period t mark
  filter_upwards [letterIdealSizeScale hC (show 0 < d₀-4 by omega),
    smooth_top.eventually (eventually_ge_atTop 5)] with m hm hr
  refine ⟨Real.exp (C*m),hm.1,hm.2,?_,?_⟩
  · exact fun s hs => ⟨one_le_pow₀ hm.1,
      letterIdealSizeBudget (show 4 ≤ d₀ by omega) hr hs hm.1 hm.2⟩
  · intro N _ b hf
    exact hb b hf

end Q484.PositiveSection
