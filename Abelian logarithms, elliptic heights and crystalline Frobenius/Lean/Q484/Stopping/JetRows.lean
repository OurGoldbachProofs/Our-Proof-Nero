import Q484.MovingCompare.OrbitRegisterCard

namespace Q484.Stopping
open Q484.Smooth Q484.MovingCompare
open scoped Classical

theorem jet_rows {k r d N : ℕ} [NeZero N] {β G : Type} [Fintype β] [Fintype G]
    (idx : Fin r ≃ Fin k × β × Fin d) (hkr : k ≤ r)
    (g : G ≃ (Fin d → ZMod N)) (P₂ P₁ : Type) [Fintype P₂] [Fintype P₁]
    [DecidableEq P₂] [DecidableEq (Fin k × β)]
    (J : ℕ) (hJ : 0 < J) (hP : Nonempty P₁) :
    let H := Fintype.card (P₁ × (((P₂ → ZMod N) × (Fin k × β → JetIndex d J)) ×
      (Fin r → Fin N)))
    0 < H ∧
      Nonempty ((((P₂ → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁) ≃ Fin H) ∧
      Nonempty (((Fin k → Fin N) × (((P₂ → ZMod N) ×
        ((Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N))) × P₁)) ≃ Fin H) := by
  intro H
  obtain ⟨m, hm, row, col, ⟨e⟩⟩ := orbit_register_card idx hkr g P₂ P₁ J hJ hP
  have he : H = m := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_fin] at hc
    unfold H
    rw [← hc]
    simp only [Fintype.card_prod]
    ring
  rw [he]
  exact ⟨hm, row, col⟩

end Q484.Stopping
