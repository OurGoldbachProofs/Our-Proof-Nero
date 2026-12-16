import Q484.Signed.CMMarkSingleTruncated
import Q484.Signed.CMMarkLetterResidual
import Q484.HeightGrid.MarkStationResidual
import Q484.HeightGrid.MarkWeighted

namespace Q484.Signed
open Q484.Smooth Q484.Compression Q484.Corners Q484.HeightGrid Q484.Upper MvPolynomial
open scoped Classical

variable {α β δ F G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype δ] [DecidableEq δ] [Field F] [NumberField F]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset δ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (raw : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (w : ↥(allSelections α (β × Fin d)) → δ → F)
    (χ : α × β → G → G →* Fˣ) (ζ : F) (Q : α × β → G → Fin d → ZMod N)
    {I T K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Nonempty (MarkParam I T)] [CharZero K] (σ : F →+* K)
    {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K} {R : MarkParam I T → ℝ}
    {base factor cut : ℕ}

set_option maxHeartbeats 3000000 in
theorem cm_mark_truncated_corrected (deg jet : α × β → ℕ) (B ε : ℝ)
    (hR : ∀ i, 0 ≤ R i) (hB : 1 ≤ B) (hε : 0 ≤ ε) (hεB : ε ≤ B)
    (D trunc star corr lift : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (shift : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a,
      MatrixExpansion c φ R base N factor cut (deg a) (jet a) B (trunc (l,a) * corr (l,a)))
    (he : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a,
      MatrixExpansion c φ R base N factor cut (deg a) (jet a) B (lift (l,a)))
    (err : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a i j,
      ‖star (l,a) i j - D (l,a) i j‖ ≤ ε)
    (herr : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a i j,
      ‖((raw (l,a)).map σ - star (l,a) + D (l,a) * (1 - corr (l,a))) i j - lift (l,a) i j‖ ≤ ε)
    (errT cost : ℝ) (hT : 0 ≤ errT) (hcost : 0 ≤ cost) (hsmall : errT * cost ≤ ε)
    (ht : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a i j,
      ‖D (l,a) i j - trunc (l,a) i j‖ ≤ errT)
    (hc : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a i j, ‖corr (l,a) i j‖ ≤ cost)
    (den : ℕ) (hw : ∀ i j, (den : F) * w i j ∈ (integralClosure ℤ F).toSubring)
    (hζ : ζ ^ N = 1) (hφ : ∀ x, φ (C x) = σ x)
    {u v : ℕ}
    (hu : u ≤ (∑ a, deg a) + ∑ a, jet a) (hv : v ≤ (∑ a, deg a) + ∑ a, jet a)
    (l : Ξ) :
    let t := J + full.card * (m-1)
    let D := Fintype.card (α × β → G) * den ^ t * t.factorial
    t ≤ ∑ a, jet a → Fintype.card (α × β → G) * den ^ t ∣ base^u * N^v →
    1 ≤ ‖(D : K)‖ * B ^ Fintype.card (α × β) →
    ∃ model : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K, MatrixExpansion c φ R base N factor cut (∑ a, deg a) (∑ a, jet a)
      (B ^ Fintype.card (α × β)) model ∧
      ∀ i j, ‖σ (letterBlocks P₀ full m J J₀ letter s raw w χ ζ Q l i j) - model i j‖ ≤
        ε * B ^ Fintype.card (α × β) := by
  exact cm_mark_letter_residual P₀ full m J J₀ letter s raw w χ ζ Q σ deg jet B ε
    hR hB hε hεB (fun a => trunc a * corr a + lift a)
    (fun l hl a => (shift l hl a).add (he l hl a) (zero_le_one.trans hB))
    (fun l hl a => cm_mark_single_truncated ((raw (l,a)).map σ) (star (l,a)) (D (l,a))
      (trunc (l,a)) (corr (l,a)) (lift (l,a)) hT hcost hsmall (err l hl a) (herr l hl a)
      (ht l hl a) (hc l hl a))
    (fun l hl a => ((shift l hl a).add (he l hl a) (zero_le_one.trans hB)).entry_bound (zero_le_one.trans hB))
    den hw hζ hφ hu hv l

end Q484.Signed


