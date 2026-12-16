import Q484.Stopping.TargetRankCommon19
import Q484.Smooth.WordLocal

namespace Q484.Stopping
open Q484.Smooth

theorem target_letter_common19 {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ)
    {s J n d T m k : ℕ} {I X : Type} [Fintype X]
    (hJ : 0 < J) (hs : (s:ℝ) / Fintype.card X ≤ (x^19)⁻¹)
    (hbig : 4*⌈x⌉₊^19*n*d*T ≤ J)
    (A P : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ)
    (hl : ∀ t (u : Fin k → ℤ), (∀ j, (u j : ℤ).natAbs ≤ m) →
      ∃ L E : Matrix X X ℂ, A t (.inl u) = P t (.inl u) + L + E ∧
        L.rank ≤ s ∧ ∀ i j, ‖E i j‖ ≤ δ)
    (hr : ∀ t mask, J * (A t (.inr mask) - P t (.inr mask)).rank ≤
      n*d*T*Fintype.card X) :
    ∃ r : ℕ, (r:ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
      ∀ t l, boundedLetter m l → ∃ L E : Matrix X X ℂ,
        A t l = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  obtain ⟨r,h₁,h₂,h₃⟩ := target_rank_common19 hx hJ hs hbig
  refine ⟨r,h₁,?_⟩
  rintro t (u | mask) hu
  · obtain ⟨L,E,eq,hL,hE⟩ := hl t u hu
    exact ⟨L,E,eq,hL.trans h₂,hE⟩
  · refine ⟨A t (.inr mask) - P t (.inr mask),0,?_,h₃ _ (hr t mask),?_⟩
    · abel
    · intro i j
      simpa using hδ

end Q484.Stopping


