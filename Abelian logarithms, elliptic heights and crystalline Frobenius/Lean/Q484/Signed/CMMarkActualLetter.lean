import Q484.Signed.CMMarkLetter
import Q484.Signed.CMMarkJet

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

set_option maxHeartbeats 1800000 in
theorem cm_mark_actual_letter (deg jet : α × β → ℕ) (B : α × β → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hB : ∀ a, 0 ≤ B a)
    (shift : ∀ l, (∃ z, letter l = Sum.inl z) → ∀ a,
      MatrixExpansion c φ R base N factor cut (deg a) (jet a) (B a) ((raw (l,a)).map σ))
    (den : ℕ) (hw : ∀ i j, (den : F) * w i j ∈ (integralClosure ℤ F).toSubring)
    (hζ : ζ ^ N = 1) (hφ : ∀ x, φ (C x) = σ x)
    {u v : ℕ}
    (hu : u ≤ (∑ a, deg a) + ∑ a, jet a) (hv : v ≤ (∑ a, deg a) + ∑ a, jet a)
    (l : Ξ) :
    let t := J + full.card * (m-1)
    let D := Fintype.card (α × β → G) * den ^ t * t.factorial
    t ≤ ∑ a, jet a → Fintype.card (α × β → G) * den ^ t ∣ base^u * N^v →
    1 ≤ ‖(D : K)‖ * ∏ a, B a →
    MatrixExpansion c φ R base N factor cut (∑ a, deg a) (∑ a, jet a) (∏ a, B a)
      ((letterBlocks P₀ full m J J₀ letter s raw w χ ζ Q l).map σ) := by
  intro t D ht hd loss
  refine cm_mark_letter P₀ full m J J₀ letter s raw w χ ζ Q σ deg jet B hR hB shift ?_ l
  rintro y ⟨mask,he⟩
  have e := cm_mark_jet P₀ full m J J₀ letter s raw w χ ζ Q y mask he den hw hζ
    c φ R σ hφ (base := base) (factor := factor) (cut := cut) (deg := ∑ a, deg a)
    (jet := ∑ a, jet a) hu hv (Finset.prod_nonneg (fun a _ => hB a)) ht hd loss
  rw [letterBlocks_right P₀ full m J J₀ letter s raw w χ ζ Q y mask he] at e
  exact e
end Q484.Signed
