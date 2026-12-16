import Q484.General.PhysicalWordReplacement
import Q484.General.ReplacementCost
namespace Q484.General
open Q484.Upper Q484.Smooth Q484.Compression Q484.Corners Q484.Local
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem replacement_budget {α β σ K G Ξ F : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β] 
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K] [Field F]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)
    (ρ : K →+* F) (V : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    {r u b c len : ℕ} (hV : ∀ i, ((Z₀ i).map ρ - V i).rank ≤ r)
    (hu : 0 < u) (hr : r * u ≤ Fintype.card (JetIndex d J₀ × G) * b) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let B := localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ V
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∀ (corr : Matrix X X K) (word : List Ξ), word.length ≤ len →
    (1 - corr).rank * u ≤ Fintype.card X * c →
      (((word.map (fun i => A i * corr)).prod).map ρ -
        (word.map (fun i => B i)).prod).rank ≤
      len * (Fintype.card X * (Fintype.card (α × β) * b + c)) / u := by
  intro A B X corr word hlen hcorr
  have h := physical_word_replacement P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ V hV corr word
  have hc := replacement_cost (Subtype P₀) (RetainedBox full m J) (α × β) G d J₀ hr
  apply (Nat.le_div_iff_mul_le hu).mpr
  refine (Nat.mul_le_mul_right u h).trans ?_
  rw [Nat.mul_assoc word.length, Nat.add_mul _ (1 - corr).rank u, Nat.mul_add (Fintype.card X)]
  exact Nat.mul_le_mul hlen (Nat.add_le_add hc hcorr)
end Q484.General

