import Q484.Criterion.DiscRight
import Q484.General.MovingMaskReceiving
namespace Q484.General
open Q484.Criterion
open Q484.Readout Q484.Main Q484.General Q484.Compression Q484.Smooth Q484.Corners
open Q484.Upper Q484.Tensor Q484.Stopping MvPolynomial
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096

variable {F K L G Ξ : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [Field L] [CharZero L] [Group G] [Fintype G] [DecidableEq G]
    {n d k r N : ℕ} [NeZero N] (β : Type) [Fintype β] [DecidableEq β]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))

theorem movingDiscReceiving (τ : F →+* ℂ) (σ : F →+* K) (φ : K →+* L)
    (x : Fin n → K) (v : Fin n → L) (hx : φ ∘ x = v) (a : Fin n → ℤ)
    (f : MvPolynomial (Fin n) ℚ) (hf : aeval v f = 0)
    (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ) (letter : Ξ → (Fin r → ℤ) ⊕ Finset (Fin r))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (Fin k × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (w : ↥(allSelections (Fin k) (β × Fin d)) → (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) → F)
    (hw : ∀ i j, τ (w i j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h))) i j)
    (χ : Fin k × β → G → G →* Fˣ) (ζ : F) (Q : Fin k × β → G → Fin d → ZMod N)
    (corr : Matrix (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) F)
    (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (U : Ξ × (Fin k × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) F))
    (word : List Ξ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hleft : ∀ l, (letter l).isLeft = true →
      letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr =
        globalBlocks (fun _ : Subtype P₀ =>
          globalShiftJointField (RetainedBox full m J) (fun r : Fin k × β => Z₀ (l,r) * U₀)))
    (hU : ∀ l ∈ word, (letter l).isLeft = true → ∀ r i j,
      localPair M δ (σ ((Z₀ (l,r) * U₀) i j)) (eval x (MvPolynomial.map σ (U (l,r) i j))))
    (hm : ∀ l ∈ word, (letter l).isLeft = false → ∀ i j,
      ‖σ ((letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr) i j)‖ ≤ M) :
    let raw := fun l => letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr
    let poly := (word.map (movingMaskPolynomial P₀ full m J J₀ letter (movingBlocks P₀ full m J J₀ s (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q) corr U)).prod
    let b := max 1 (Fintype.card (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) : ℝ) * M^(Fintype.card (Fin k × β) + 1)
    ∀ i j, localPair (b^word.length)
      ((word.length : ℝ) * (δ * (Fintype.card (Fin k × β) : ℝ) * M^Fintype.card (Fin k × β)) * b^word.length)
      (σ ((word.map raw).prod i j)) (eval x (MvPolynomial.map σ (poly i j))) := by
  intro raw poly b i j
  have result := movingMaskReceiving P₀ full m J J₀ letter s Z₀ w χ ζ Q
    (movingBlocks P₀ full m J J₀ s (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q)
    corr U₀ U σ x word hM hδ hleft hU
    (discRight β h τ σ φ x v hx a f hf P₀ full m J J₀ letter s Z₀ w hw χ ζ Q) hm i j
  convert result using 1 <;> congr! 12 <;> apply Subsingleton.elim
end Q484.General



