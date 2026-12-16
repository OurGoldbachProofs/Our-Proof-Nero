import Q484.Signed.CMMarkGlobalBlocks
import Q484.Signed.CMMarkJoint
import Q484.Upper.LetterBlocks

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
    [Nonempty (MarkParam I T)] (σ : F →+* K)
    {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K} {R : MarkParam I T → ℝ}
    {base size factor cut : ℕ}

set_option maxHeartbeats 1800000 in
theorem cm_mark_letter (deg jet : α × β → ℕ) (B : α × β → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hB : ∀ a, 0 ≤ B a)
    (shift : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a,
      MatrixExpansion c φ R base size factor cut (deg a) (jet a) (B a) ((raw (l,a)).map σ))
    (mask : ∀ l, (∃ t, letter l = Sum.inr t) →
      MatrixExpansion c φ R base size factor cut (∑ a, deg a) (∑ a, jet a) (∏ a, B a)
        ((globalBlocks (fun x : Subtype P₀ =>
          globalJet full m J J₀ (fun i j => (s l : F) * w i j) χ (ζ ^ s l) Q x.val)).map σ))
    (l : Ξ) :
    MatrixExpansion c φ R base size factor cut (∑ a, deg a) (∑ a, jet a) (∏ a, B a)
      ((letterBlocks P₀ full m J J₀ letter s raw w χ ζ Q l).map σ) := by
  cases e : letter l with
  | inl z =>
    rw [letterBlocks_left P₀ full m J J₀ letter s raw w χ ζ Q l z e]
    apply cm_mark_global_blocks_map
    intro _
    exact cm_mark_joint (RetainedBox full m J) (fun a => raw (l,a)) σ deg jet B
      (shift l ⟨z,e⟩) hR hB
  | inr t =>
    rw [letterBlocks_right P₀ full m J J₀ letter s raw w χ ζ Q l t e]
    exact mask l ⟨t,e⟩

end Q484.Signed
