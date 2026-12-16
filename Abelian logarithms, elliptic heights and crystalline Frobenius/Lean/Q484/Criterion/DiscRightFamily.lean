import Q484.Criterion.DiscRight
import Q484.PositiveSection.LetterRates
import Q484.Division.ReceivePadic
open NumberField IsDedekindDomain Q484.PositiveSection Q484.Division
namespace Q484.Criterion
open Q484.Readout Q484.Main Q484.General Q484.Compression Q484.Smooth Q484.Corners
open Q484.Upper Q484.Tensor Q484.Stopping MvPolynomial
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096

variable {F K L G Ξ : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    [NormedField L] [Algebra K L] [CharZero L] [Group G] [Fintype G] [DecidableEq G]
    {n d k r N : ℕ} [NeZero N] (β : Type) [Fintype β] [DecidableEq β]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))


theorem discRightFamily (τ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (x : ∀ u, Fin n → receiveField F p place u) (v : Fin n → L)
    (hx : ∀ u, ∃ φ : receiveField F p place u →+* L, Isometry φ ∧
      (∀ c, φ (algebraMap F (receiveField F p place u) c) = σ u c) ∧ φ ∘ x u = v)
    (a : Fin n → ℤ)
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
    (corr : Matrix (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) ×
      (Fin k × β → JetIndex d J₀))) (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) ×
      (Fin k × β → JetIndex d J₀))) F)
    (size : ℝ)
    (hr : letterRates p place size (fun l =>
      letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr)) :
    let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let Apoly := movingBlocks P₀ full m J J₀ s
      (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q
    ∀ u, let ρ := algebraMap F (receiveField F p place u)
         (∀ l, (letter l).isLeft = false → (Apoly l).map (eval₂Hom ρ (x u)) = (A l).map ρ) ∧
         (∀ l i j, ‖ρ ((A l * corr) i j)‖ ≤ (2:ℝ)^size) := by
  intro A Apoly u ρ
  obtain ⟨φ,_,_,hv⟩ := hx u
  exact ⟨fun l hl => discRight β h τ ρ φ (x u) v hv a f hf P₀ full m J J₀ letter s Z₀ w hw
    χ ζ Q l hl, hr.1 u⟩

end Q484.Criterion
