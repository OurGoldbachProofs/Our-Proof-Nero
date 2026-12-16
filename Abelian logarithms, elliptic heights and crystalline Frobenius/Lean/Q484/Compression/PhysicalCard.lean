import Q484.Stopping.TargetGridLabels
import Q484.Stopping.IndexCard
import Q484.Compression.BoxCount

set_option backward.isDefEq.respectTransparency false
namespace Q484.Compression
open Q484.Stopping Q484.Corners Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

theorem physical_card (β W₀ : Type) [Fintype β] [DecidableEq β] [Fintype W₀]
    {power d k N M total : ℕ} [NeZero N] {κ G : Type} [Fintype κ] [Fintype G]
    (e : (Fin power → Fin d) ≃ κ) (S₀ : AddSubgroup (κ → ZMod N))
    (hs : S₀.index = M) (idx : Fin k ≃ Fin power × β × Fin d)
    (g : G ≃ Multiplicative (Fin d → ZMod N)) (J : ℕ)
    (hsel : total = d^power * (collapsedFull ↥((fullSelectionIndices (Fin power)
      (β × Fin d))ᶜ) (Fin power → β)).card) :
    let P₀ := allowedLabels β (↑(S₀.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin power → Fin d) → ZMod N))
    let P₂ := ↥((fullSelectionIndices (Fin power) (β × Fin d))ᶜ)
    let full := collapsedFull P₂ (Fin power → β)
    let X₀ := Subtype P₀ × ((RetainedBox full M J × (Fin power × β → G)) × W₀)
    let Y := JetIndex (fullᶜ).card J × (((P₂ → ZMod N) × W₀) × (Fin k → Fin N))
    Fintype.card X₀ = N^total * Fintype.card Y := by
  intro P₀ P₂ full X₀ Y
  have hc : M * Fintype.card (Multiplicative S₀) = N^(d^power) := by
    rw [← index_card_multiplicative S₀ M hs,
      Fintype.card_congr (Multiplicative.toAdd : Multiplicative (κ → ZMod N) ≃ _),
      Fintype.card_fun, ZMod.card, ← Fintype.card_congr e, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hg : Fintype.card (Fin power × β → G) = Fintype.card (Fin k → Fin N) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_congr g,
      Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Fin d → ZMod N) ≃ _),
      Fintype.card_fun, ZMod.card, Fintype.card_congr idx, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    congr 1
    ac_rfl
  have hl : Fintype.card (Subtype P₀) = Fintype.card (Multiplicative S₀)^full.card *
      Fintype.card (P₂ → ZMod N) := by
    rw [Fintype.card_congr (targetGridLabels e S₀ β), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_coe]
  change total = d^power * full.card at hsel
  unfold X₀ Y
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, hg,
    Fintype.card_congr (retainedBoxEquiv full M J), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hl, hsel, pow_mul, ← hc, mul_pow]
  simp only [Fintype.card_prod]
  ac_rfl

end Q484.Compression
