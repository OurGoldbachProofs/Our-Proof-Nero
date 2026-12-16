import Q484.General.FieldBlockDifference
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

def localPhysicalLetter (l : Ξ) :=
  Sum.elim (fun _ => globalBlocks (fun _ : Subtype P₀ =>
    globalShiftJointField (RetainedBox full m J) (fun a => V (l,a))))
    (fun _ => (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l).map ρ) (letter l)

theorem field_letter_difference {r : ℕ} (h : ∀ i, ((Z₀ i).map ρ - V i).rank ≤ r) (l : Ξ) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let B := localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ V
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∀ corr : Matrix X X K,
      ((A l * corr).map ρ - B l).rank ≤
        (Sum.elim (fun _ => Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
          (Fintype.card (α × β) * r * Fintype.card (JetIndex d J₀ × G) ^
           (Fintype.card (α × β) - 1)))) (fun _ => 0) (letter l)) + (1 - corr).rank := by
  intro A B X corr
  apply Q484.Local.wordLocalCost
  unfold A B localPhysicalLetter
  cases hl : letter l with
  | inl v =>
    rw [letterBlocks_left P₀ full m J J₀ letter s _ w χ ζ Q l v hl]
    exact field_block_difference _ _ ρ _ _ (fun a => h (l,a))
  | inr mask =>
    simp only [Sum.elim_inr, sub_self, Matrix.rank_zero, le_refl]
end Q484.General

