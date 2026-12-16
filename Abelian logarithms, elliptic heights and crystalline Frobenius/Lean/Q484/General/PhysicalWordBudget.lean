import Q484.General.PhysicalWordDifference
import Q484.General.PhysicalRankBudget
namespace Q484.General
open Q484.Upper Q484.Smooth Q484.Compression Q484.Corners Q484.Local
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem physical_word_budget {α β σ K G Ξ F : Type} [Fintype α] [Fintype β]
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
    (τ : K →+* ℂ) (ρ : K →+* F) (bad : Finset G) {R : ℝ} {cc bound : ℕ}
    (hR : 1 ≤ R) (hbad : bad.card * ⌊R⌋₊^40 ≤ 2 * Fintype.card G) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let B := letterBlocks P₀ full m J J₀ letter s (fun i => deleteRaw bad (Z₀ i)) w χ ζ Q
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∀ (corr : Matrix X X K), ((1 - corr).rank:ℝ) * R^29 ≤ Fintype.card X * (8*(cc:ℝ)) →
    ∀ (word : List Ξ), word.length ≤ bound →
      (((word.map (fun i => A i * corr)).prod).map ρ -
        (word.map (fun i => (B i).map ρ)).prod).rank ≤
      bound * (Fintype.card X * (Fintype.card (α × β) * 2 + 8*cc)) / ⌊R⌋₊^29 := by
  intro A B X corr hcorr word hlen
  have budget := physical_rank_budget (factors := Fintype.card (α × β)) hR hbad hcorr hlen
  exact budget.2 _ (physical_word_difference P₀ full m J J₀ letter s Z₀ w χ ζ Q τ ρ bad budget.1 corr word)
end Q484.General

