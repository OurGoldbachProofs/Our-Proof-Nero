import Q484.Main.StageLattice
import Q484.Stopping.Saturated

namespace Q484.Stopping

open Q484.Main Finset

variable {κ : Type} [Fintype κ]

theorem sectionBasis (F : Set (κ → ℤ)) (g : κ → ℤ) (R T : ℕ)
    (hF : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R) (hg : ∀ i, (g i).natAbs ≤ T) :
    ∃ r m : ℕ, r + m = Fintype.card κ ∧
      ∃ b : Module.Basis (Fin m) ℤ (integralSolutions (insert g F)),
      (∀ i k, |(b i : κ → ℤ) k| ≤ (r.factorial : ℤ) * ((max R T : ℕ) : ℤ)^r * m) ∧
      equationSpace ℚ (insert g F) = Submodule.span ℚ
        (Set.range fun i => fun k => ((b i : κ → ℤ) k : ℚ)) := by
  have h (f) (hf : f ∈ insert g F) (k) : (f k).natAbs ≤ max R T := by
    rcases hf with rfl | h
    · exact (hg k).trans (le_max_right _ _)
    · exact (hF f h k).trans (le_max_left _ _)
  obtain ⟨r,m,he,b,hb⟩ := saturatedBasis _ _ _ (integralSolutions_iff _) h
  exact ⟨r,m,he,b,hb,saturatedSpan _ _ (integralSolutions_iff _) b⟩

end Q484.Stopping
