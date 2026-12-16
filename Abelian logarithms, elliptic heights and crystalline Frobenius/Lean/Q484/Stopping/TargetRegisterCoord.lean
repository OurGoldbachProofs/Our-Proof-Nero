import Q484.Compression.CollapsedRank
import Q484.Main.Orbit

namespace Q484.Stopping
open Q484.Compression Q484.Main

theorem target_register_coord (k n : ℕ) (β P₂ : Type) [Fintype β] [Fintype P₂]
    (b : ℕ) (enum : Fin b ≃ (Fin k → Letter (Fin n))) :
    let full := collapsedFull P₂ (Fin k → β)
    let κ := Fin k → Letter (Fin n)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    b * Fintype.card β ^ k = d ^ k * full.card ∧
      Nonempty (Fin (b * Fintype.card β ^ k) ≃ ↥full × κ) := by
  intro full κ d
  have hb : b = Fintype.card κ := (Fintype.card_fin b).symm.trans (Fintype.card_congr enum)
  have hf : full.card = Fintype.card β ^ k := by
    rw [show full = collapsedFull P₂ (Fin k → β) from rfl]
    simp only [collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  constructor
  · rw [hb, hf]
    simp only [κ, d, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, one_mul]
  · refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
    rw [Fintype.card_prod, Fintype.card_coe, hf, hb, mul_comm]

end Q484.Stopping
