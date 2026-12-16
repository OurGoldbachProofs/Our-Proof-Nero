import Q484.Criterion.DiscDirection
import Q484.General.MovingGlobalMap
import Q484.Tensor.LocalPath

namespace Q484.Criterion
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


theorem discRight (τ : F →+* ℂ) (σ : F →+* K) (φ : K →+* L)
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
    (l : Ξ) (hl : (letter l).isLeft = false) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l
    let P := movingBlocks P₀ full m J J₀ s
      (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q l
    P.map (eval₂Hom σ x) = A.map σ := by
  intro A P
  cases he : letter l with
  | inl u => simp [he] at hl
  | inr mask =>
    exact movingBlocks_eval₂ P₀ full m J J₀ letter s Z₀
      (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q l mask he σ x w
      (discDirection β h τ σ φ x v hx a f hf w hw)

end Q484.Criterion
