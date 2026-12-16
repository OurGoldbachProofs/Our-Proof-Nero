import Q484.Compression.SelectedGridData
import Q484.Compression.AmbientCharacter

noncomputable section
namespace Q484.Compression
set_option synthInstance.maxSize 1536

variable {α β γ τ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype τ] [DecidableEq τ]
    {N : ℕ} [NeZero N] (H : AddSubgroup (τ → ZMod N)) [Fintype H]

theorem selected_grid_witness (r : α × (β × γ) → ℤ)
    (v : (α → γ) → τ → ℤ) (z : (τ → ℤ) →+ ℂ)
    (R : α → ℕ) (V : τ → ℕ)
    (hr : ∀ a b c, (r (a,b,c)).natAbs ≤ R a)
    (hv : ∀ g t, (v g t).natAbs ≤ V t) :
    let F := fullSelectionIndices α (β × γ)
    let U := collapsedFull ↥(Fᶜ) (α → β)
    let E := expandMatrix F (fullDirectionMatrix β (fun g => z (v g)))
    let x := fun j : ↥U => selectionFrequency r (collapsedEquiv ↥(Fᶜ) (α → β) j)
    ∃ δ : ↥U → τ → ℤ,
      (∀ j : ↥U, phaseCoordinates (allSelections α (β × γ)) E
        (fun i => (r i : ℂ)) j.val = z (δ j)) ∧
      (∀ j t, (δ j t).natAbs ≤ Fintype.card (α → γ) * ((∏ a, R a) * V t)) ∧
      ∀ (a : ↥U → (α → γ) → ZMod N) (t : ↥U → H),
        (∏ j : ↥U, ∏ g, ZMod.stdAddChar
          (a j g + ∑ i, (v g i : ZMod N) * (t j).val i) ^ x j g) =
          ∏ j : ↥U, (∏ g, ZMod.stdAddChar (a j g) ^ x j g) * gridLabel H (δ j) (t j) := by
  intro F U E x
  obtain ⟨hz, hb⟩ := selected_grid_data r v z R V hr hv
  refine ⟨fun j => directionDelta v (x j), hz, hb, ?_⟩
  intro a t
  exact Finset.prod_congr rfl fun j _ => grid_ambient_character H v (x j) (a j) (t j)

end Q484.Compression
