import Q484.Upper.MaskWordFamily
import Q484.Upper.PolyFamilyMerge
import Q484.Criterion.FactorMass
import Q484.General.MaskPolynomial
import Q484.Upper.PolyAssemblyL1
import Q484.Upper.PolyFamilyJoint
import Q484.Local.EnvelopeIdeal
noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.General Q484.Compression Q484.Corners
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
    (corr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)

open MvPolynomial
variable {V T : Type} [Fintype V]
    (U : T → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))

open NumberField

theorem maskWordInputs (n degree : ℕ) (b h : ℝ) {B₀ H₀ : ℝ}
    (hd : ∀ v u i j, (U v u i j).totalDegree ≤ degree)
    (a : InfinitePlace K → ℝ)
    (hA : ∀ (τ : InfinitePlace K) v u i j e, ‖τ.embedding ((U v u i j).coeff e)‖ ≤ a τ)
    (hmax : ∀ τ, a τ ≤ B₀)
    (henv : jointEnvelope (fun z => ∃ v u i j e, (U v u i j).coeff e = z) H₀)
    (henvMask : jointEnvelope (fun z => ∃ l, (letter l).isLeft = false ∧
      ∃ i j, (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr) i j = z) h)
    (hm : ∀ (τ : K →ₐ[ℚ] ℂ) l, (letter l).isLeft = false → ∀ i j,
      ‖τ ((letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr) i j)‖ ≤ b) :
    let B := max 1 (max B₀ b)
    let H := H₀ + h
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let Y := Fintype.card (α × β)
    let terms := fun v => maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q corr (U v)
    let mass := max 1 (Fintype.card X : ℝ) * (((Y * degree : ℕ) : ℝ) + 1)^Fintype.card V *
        max B ((((degree:ℝ)+1)^Fintype.card V * B)^Y)
    let deg := n * (Y * degree)
    jointEnvelope (fun z => ∃ v : T, ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (terms v)).prod i j).coeff e = z)
      (n * ((max 1 Y : ℕ) * (H + Real.log (((degree : ℝ)+1)^Fintype.card V)) +
        Real.log (max 1 (Fintype.card X : ℝ) * (((Y * degree : ℕ) : ℝ)+1)^Fintype.card V))) ∧
    ∀ v (L : List Ξ), L.length ≤ n → ∀ i j,
      let p := (L.map (terms v)).prod i j
      p.totalDegree ≤ deg ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
        ((deg:ℝ)+1)^Fintype.card V * mass^n := by
  intro B H
  have hl : jointEnvelope (K := K) (fun z =>
      ∃ v l, (letter l).isLeft = true ∧ ∃ r i j e, (U v (l,r) i j).coeff e = z) H₀ := by
    refine henv.mono ?_ le_rfl
    rintro z ⟨v,l,_,r,i,j,e,he⟩
    exact ⟨v,(l,r),i,j,e,he⟩
  exact maskWordFamily P₀ full m J J₀ letter s Z₀ w χ ζ Q corr U n degree
    (B := B) (H := H) (le_max_left _ _)
    (fun v l _ r => hd v (l,r))
    (fun τ v l _ r i j e => (Q484.Criterion.factorCoeffBound U a B₀ hA hmax τ v (l,r) i j e).trans
      ((le_max_left _ b).trans (le_max_right _ _)))
    (fun τ l he i j => (hm τ l he i j).trans
      ((le_max_right B₀ _).trans (le_max_right _ _)))
    (hl.merge henvMask)

end Q484.Upper
