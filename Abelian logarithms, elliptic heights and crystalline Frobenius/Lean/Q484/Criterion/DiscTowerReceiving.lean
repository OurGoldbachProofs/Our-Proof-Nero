import Q484.General.MovingDiscReceiving
import Q484.Upper.MaskShiftMul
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


theorem discTowerReceiving (τ : F →+* ℂ)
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
    (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (U : ↥(primesOverFinset place (𝓞 F)) → Ξ × (Fin k × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (Fin n) F))
    (word : List Ξ) (size prec : ℝ) (hs : 0 ≤ size)
    (hcorr : corr = globalBlocks (fun _ : Subtype P₀ =>
          globalShiftJointField (RetainedBox full m J) (fun _ : Fin k × β => U₀)))
    (hr : letterRates p place size (fun l =>
      letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr))
    {small : ℝ} (hle : small ≤ size)
    (hU : ∀ u, let ρ := algebraMap F (receiveField F p place u)
               ∀ l ∈ word, (letter l).isLeft = true → ∀ r i j,
               localPair ((2:ℝ)^small) ((2:ℝ)^(-40*prec)) (ρ ((Z₀ (l,r) * U₀) i j))
                 (eval (x u) (MvPolynomial.map ρ (U u (l,r) i j)))) :
    ∀ u, let ρ := algebraMap F (receiveField F p place u)
         let M := (2:ℝ)^size
         let δ := (2:ℝ)^(-40*prec)
         let raw := fun l => letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr
         let poly := (word.map (movingMaskPolynomial P₀ full m J J₀ letter (movingBlocks P₀ full m J J₀ s (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q) corr (U u))).prod
         let b := max 1 (Fintype.card (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) : ℝ) * M^(Fintype.card (Fin k × β) + 1)
         ∀ i j, localPair (b^word.length)
           ((word.length : ℝ) * (δ * (Fintype.card (Fin k × β) : ℝ) * M^Fintype.card (Fin k × β)) * b^word.length)
           (ρ ((word.map raw).prod i j)) (eval (x u) (MvPolynomial.map ρ (poly i j))) := by
  intro u ρ M δ raw poly b
  obtain ⟨φ,_,_,hv⟩ := hx u
  have hM : 1 ≤ M := Real.one_le_rpow (by norm_num) hs
  have hd : 0 ≤ δ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).le
  refine movingDiscReceiving β h τ ρ φ (x u) v hv a f hf P₀ full m J J₀ letter s Z₀ w hw
    χ ζ Q corr U₀ (U u) word hM hd ?_ ?_ (fun l _ _ => hr.1 u l)
  · rw [hcorr]
    exact maskShiftMul P₀ full m J J₀ letter s Z₀ w χ ζ Q U₀
  · intro l hl he r i j
    obtain ⟨h₁,h₂,h₃⟩ := hU u l hl he r i j
    have hb : (2:ℝ)^small ≤ (2:ℝ)^size := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    exact ⟨h₁.trans hb,h₂.trans hb,h₃⟩

end Q484.Criterion
