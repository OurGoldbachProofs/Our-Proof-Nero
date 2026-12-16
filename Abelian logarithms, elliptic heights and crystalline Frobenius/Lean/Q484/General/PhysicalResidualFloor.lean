import Q484.General.PhysicalResidual
import Q484.General.ResidualWaveRank
namespace Q484.General
open Q484.Tensor Q484.Upper Q484.Smooth Q484.Compression Q484.Corners Q484.Local
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem physical_residual_floor {α β σ K G Ξ F : Type} [Fintype α] [Fintype β]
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
    {m₀ s₀ n rows : ℕ} {y : ℝ}
    (hR : 1 ≤ R) (hbad : bad.card * ⌊R⌋₊^40 ≤ 2 * Fintype.card G) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let B := letterBlocks P₀ full m J J₀ letter s (fun i => deleteRaw bad (Z₀ i)) w χ ζ Q
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    ∀ (corr : Matrix X X K), ((1 - corr).rank:ℝ) * R^29 ≤ Fintype.card X * (8*(cc:ℝ)) →
    let unused := bound * (Fintype.card X * (Fintype.card (α × β) * 2 + 8*cc)) / ⌊R⌋₊^29
    ∀ (word : waveDomain m₀ s₀ y → List Ξ), (∀ z, (word z).length ≤ bound) →
    let base := fun z => ((word z).map (fun i => A i * corr)).prod
    let original := fun z => ((word z).map (fun i => (B i).map ρ)).prod
    ∀ (π : Equiv.Perm X) (sample : waveDomain m₀ s₀ y → Matrix X X F)
        (correction : Matrix X X K) (lift : Fin (m₀*s₀) × Bool → ℤ → Matrix X X K)
        (u : Fin (m₀*s₀) × Bool → ℕ → ℤ),
    (∀ t j, j ∈ waveIndices y → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) →
    0 < n → (1 - correction).rank * n ≤ 2 * rows * Fintype.card X →
    (∀ z : waveDomain m₀ s₀ y, ((lift z.1.1 z.1.2).map ρ).rank ≤
      ((base z).map ρ - original z + sample z * (1 - (waveShear π correction).map ρ)).rank) →
    ∀ ψ : K →+* ℂ, ∀ t j, j ∈ waveIndices y → ((lift t (u t j)).map ψ).rank ≤
      unused + (2 * rows * Fintype.card X) / n := by
  intro A B X corr hcorr unused word hlen base original π sample correction lift u
  intro hu hn hcorrection hlift ψ t j hj
  have hc : (1 - correction).rank ≤ 2 * rows * Fintype.card X / n :=
    (Nat.le_div_iff_mul_le hn).mpr hcorrection
  let z : waveDomain m₀ s₀ y := ⟨(t, u t j), hu t j hj⟩
  refine (embedding_rank_le ρ ψ (lift t (u t j))).trans ((hlift z).trans ?_)
  refine (whole_error_rank ρ π (base z) correction (original z) (sample z)).trans ?_
  exact Nat.add_le_add (physical_word_budget P₀ full m J J₀ letter s Z₀ w χ ζ Q τ ρ bad hR hbad
    corr hcorr (word z) (hlen z)) hc
end Q484.General

