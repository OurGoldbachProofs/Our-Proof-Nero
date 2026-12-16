import Q484.Compression.CollapsedEquiv
import Q484.Smooth.MultiJet

namespace Q484.Stopping
open Q484.Compression Q484.Smooth
noncomputable section

theorem targetGridBase {k k₁ N d J : ℕ} [NeZero N] (hJ : 0 < J)
    (P β Q : Type) [Fintype β] [Nonempty β] [Finite Q] [Nonempty Q] :
    let F := collapsedFull P (Fin k₁ → β)
    Nonempty ((↥F → Fin (Nat.card Q)) ×
      (((P → ZMod N) × (Fin k₁ × β → JetIndex d J)) × (Fin k → Fin N))) ∧
      Nonempty ↥F := by
  intro F
  have hq : 0 < Nat.card Q := Nat.card_pos
  let j : JetIndex d J := ⟨fun _ => 0, by simpa [jetDegree] using hJ⟩
  exact ⟨⟨fun _ => ⟨0,hq⟩, (fun _ => 0, fun _ => j), fun _ => ⟨0,NeZero.pos N⟩⟩,
    ⟨(collapsedEquiv P (Fin k₁ → β)).symm (fun _ => Classical.choice ‹Nonempty β›)⟩⟩

def targetGridCoord {k b B : ℕ} (P κ : Type) (enum : Fin b ≃ κ) :
    Fin (b * B^k) ≃ ↥(collapsedFull P (Fin k → Fin B)) × κ :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans
    (((Fintype.equivFinOfCardEq (α := Fin k → Fin B)
      (by simp [Fintype.card_fun] : Fintype.card (Fin k → Fin B) = B^k)).symm.trans
      (collapsedEquiv P (Fin k → Fin B)).symm).prodCongr enum)

end
end Q484.Stopping
