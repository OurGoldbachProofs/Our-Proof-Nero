import Q484.General.FieldLetterDifference
import Q484.Local.WordLocalCost

noncomputable section
namespace Q484.General
open Q484.Upper Q484.Smooth Q484.Compression Q484.Corners
open scoped Classical

variable {α β σ K G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] (ρ : K →+* F)
    (V : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)

theorem local_letter_rank
    (B : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    {r : ℕ} (h : ∀ i, (V i - B i).rank ≤ r) (l : Ξ) :
    (localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ V l -
      localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ B l).rank ≤
        Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
          (Fintype.card (α × β) * r * Fintype.card (JetIndex d J₀ × G) ^
           (Fintype.card (α × β) - 1))) := by
  unfold localPhysicalLetter
  cases letter l with
  | inl v =>
    exact field_block_difference (Subtype P₀) (RetainedBox full m J) (RingHom.id F)
      (fun a => V (l,a)) (fun a => B (l,a)) (fun a => h (l,a))
  | inr mask =>
    simp
end Q484.General
