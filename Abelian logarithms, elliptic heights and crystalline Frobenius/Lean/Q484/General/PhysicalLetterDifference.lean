import Q484.General.JointBlockDifference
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

theorem physical_letter_difference {F : Type} [Field F] (τ : K →+* ℂ) (ρ : K →+* F)
    (V : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {r : ℕ} (h : ∀ i, (Z₀ i - V i).rank ≤ r) (l : Ξ) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let B := letterBlocks P₀ full m J J₀ letter s V w χ ζ Q
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∀ corr : Matrix X X K,
      ((A l * corr).map ρ - (B l).map ρ).rank ≤
        (Sum.elim (fun _ => Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
          (Fintype.card (α × β) * r * Fintype.card (JetIndex d J₀ × G) ^
           (Fintype.card (α × β) - 1)))) (fun _ => 0) (letter l)) + (1 - corr).rank := by
  intro A B X corr
  apply Q484.Local.wordLocalCost
  apply (mapped_difference_rank ρ _ _).trans
  unfold A B
  cases hl : letter l with
  | inl v =>
    rw [letterBlocks_left P₀ full m J J₀ letter s _ w χ ζ Q l v hl,
        letterBlocks_left P₀ full m J J₀ letter s _ w χ ζ Q l v hl]
    exact joint_block_difference _ _ τ _ _ (fun a => h (l,a))
  | inr mask =>
    rw [letterBlocks_right P₀ full m J J₀ letter s _ w χ ζ Q l mask hl,
        letterBlocks_right P₀ full m J J₀ letter s _ w χ ζ Q l mask hl, sub_self, Matrix.rank_zero]
    exact le_rfl
end Q484.General

