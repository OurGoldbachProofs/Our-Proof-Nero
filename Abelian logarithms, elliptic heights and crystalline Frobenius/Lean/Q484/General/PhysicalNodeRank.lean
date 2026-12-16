import Q484.General.NodeFactorRank
import Q484.General.LocalLetterRank
import Q484.General.PhysicalNodeEval
namespace Q484.General
open Q484.Smooth Q484.Local Q484.Upper Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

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

open MvPolynomial
variable {V : Type}
theorem physical_node_rank {F : Type} [Field F] (ρ : K →+* F) (y : V → K)
    (π : Equiv.Perm (JetIndex d J₀ × G))
    (raw : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (lift : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {r : ℕ} (hl : ∀ i, (lift i).rank ≤ r) (l : Ξ) :
    let U := fun i => waveShear π (raw i) * (waveShear π corr).map C + (lift i).map C
    let B := fun i => waveShear π (raw i)
    let A := physicalPolynomial (V := V) P₀ full m J J₀ letter s Z₀ w χ ζ Q
    (((A U l).map (eval y)).map ρ - ((A B l).map (eval y)).map ρ).rank ≤
      Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
        (Fintype.card (α × β) * ((1 - corr).rank + r) * Fintype.card (JetIndex d J₀ × G) ^
          (Fintype.card (α × β) - 1))) := by
  intro U B A
  unfold A
  rw [physical_node_eval_map, physical_node_eval_map]
  exact local_letter_rank P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ _ _
    (fun i => (node_factor_rank_shear ρ y π (raw i) corr (lift i)).trans
      (Nat.add_le_add_left (hl i) _)) l
end Q484.General

