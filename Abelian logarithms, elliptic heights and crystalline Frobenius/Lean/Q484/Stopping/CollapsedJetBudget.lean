import Q484.Stopping.NodeJetBudget
import Q484.Compression.CollapsedEquiv

namespace Q484.Stopping
open Q484.Compression Q484.Smooth Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem collapsed_jet_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {k d c : ℕ} (γ : Type) [Fintype γ] (hk : 2 ≤ k)
    (hc : k*(Fintype.card γ+1)^k + (2*d)*k + k*k*Fintype.card γ ≤ c) :
    ∀ᶠ j in atTop, let B := ⌈(X (m j))^3⌉₊
      let N := (m j)^k
      let P := ↥((fullSelectionIndices (Fin k) (Fin B × γ))ᶜ)
      let full := collapsedFull P (Fin k → Fin B)
      ∀ [NeZero N] {W₂ W₃ : Type} [Fintype W₂] [Fintype W₃],
      Fintype.card W₃ = Fintype.card ((P → ZMod N) ×
        (Fin k × Fin B → JetIndex d (jetOrder (m j)))) →
      Fintype.card W₃ * N^(k*(B*Fintype.card γ)) = Fintype.card W₂ * N^k →
      full.card = B^k ∧ (fullᶜ).card ≤ c*((1+B)^k-full.card) ∧
      Fintype.card W₂ ≤ (m j)^(c*((1+B)^k-full.card)) := by
  filter_upwards [node_jet_budget h γ hk hc] with j bound
  intro B N P full nz W₂ W₃ _ _ h₃ hcard
  obtain ⟨hp,hw⟩ := bound (W₂:=W₂) (W₃:=W₃) h₃ hcard
  have hf : full.card = B^k := by
    simp only [full, collapsedFull, Finset.card_map, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hpc : (fullᶜ).card = Fintype.card P := by
    simp only [Finset.card_compl, Fintype.card_sum, hf, Fintype.card_fun, Fintype.card_fin,
      Nat.add_sub_cancel]
  rw [hpc, hf]
  exact ⟨rfl,hp,hw⟩

end Q484.Stopping
