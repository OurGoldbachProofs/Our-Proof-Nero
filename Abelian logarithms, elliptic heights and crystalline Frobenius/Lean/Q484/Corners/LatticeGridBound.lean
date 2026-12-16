import Q484.Corners.InstallLattice
import Q484.Compression.AssembleCoset

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Criterion Matrix
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {w : ℕ} (A : Matrix (α → γ) (Fin w) ℤ)

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))
local notation "E₁" => (collapsedEquiv P₁ (α → β))

theorem lattice_grid_bound (a : ↥S₁) (f : α → β) (V : Fin w → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hh : ∀ g, ‖∑ i, (A g i : ℂ) * V i‖ ≤ H) :
    ‖∑ i, ((Aᵀ *ᵥ fullDelta ℤ a f) i : ℂ) * V i‖ ≤ H := by
  by_cases h : ∃ g, a = (fullPair f g).val
  · obtain ⟨g,hg⟩ := h
    have he : Aᵀ *ᵥ fullDelta ℤ a f = A g := by
      funext i
      change (∑ b, A b i * fullDelta ℤ a f b) = A g i
      rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
      · simp [fullDelta, hg]
      · intro b _ hb
        have hn : a ≠ (fullPair f b).val := by
          intro eq
          have hc := congrArg fullDirectionChoice (show fullPair f b = fullPair f g from
            Subtype.ext (eq.symm.trans hg))
          rw [fullPair_choice, fullPair_choice] at hc
          exact hb (funext fun t => congrArg Prod.snd (congrFun hc t))
        simp [fullDelta, hn]
    rw [he]
    exact hh g
  · have he : fullDelta ℤ a f = 0 := by
      funext g
      simp [fullDelta, show a ≠ (fullPair f g).val from fun h' => h ⟨g,h'⟩]
    rw [he]; simpa using hH

end Q484.Corners
