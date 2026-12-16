import Q484.Criterion.DiscTowerReceiving
import Q484.Criterion.DiscWordPrecision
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


theorem jet_disc_letter (τ : F →+* ℂ)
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
    (size prec : ℝ) (hs : 0 ≤ size)
    (hcorr : corr = globalBlocks (fun _ : Subtype P₀ =>
          globalShiftJointField (RetainedBox full m J) (fun _ : Fin k × β => U₀)))
    (hr : letterRates p place size (fun l =>
      letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr))
    {small : ℝ} (hle : small ≤ size)
    {T : Type} (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (henc : ∀ t l, (letter (encode t l)).isLeft = l.isLeft)
    (hU : ∀ u, let ρ := algebraMap F (receiveField F p place u)
               ∀ t l, boundedLetter m l → l.isLeft = true → ∀ r i j,
               localPair ((2:ℝ)^small) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z₀ (encode t l,r) * U₀) i j))
                 (eval (x u) (MvPolynomial.map ρ (U u (encode t l,r) i j))))
    (u₀ : ℝ) (hu : 0 ≤ u₀) (hp : 0 ≤ prec)
    (hX : (Fintype.card (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) : ℝ) ≤ (2:ℝ)^u₀)
    (hy : ((k * (3 * 2^k) : ℕ):ℝ)*Fintype.card (Fin k × β) ≤ (2:ℝ)^prec)
    (hc : (u₀ + size * ((Fintype.card (Fin k × β):ℝ)+1)) * (((k * (3 * 2^k) : ℕ):ℝ)+1) ≤ 9*prec)
    (hk : 2 ≤ k) :
    let raw := fun l => letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr
    let letters := fun u => movingMaskPolynomial P₀ full m J J₀ letter (movingBlocks P₀ full m J J₀ s
      (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q) corr (U u)
    ∀ u t l, boundedLetter m l → ∀ i j,
      ‖algebraMap F (receiveField F p place u) (raw (encode t l) i j) -
        eval (x u) (MvPolynomial.map (algebraMap F (receiveField F p place u))
          (letters u (encode t l) i j))‖ ≤ (2:ℝ)^(-50*prec) := by
  intro raw letters u t l hl i j
  have hh := discTowerReceiving β h τ p place σ x v hx a f hf P₀ full m J J₀
    letter s Z₀ w hw χ ζ Q corr U₀ U [encode t l] size (2*prec) hs hcorr hr hle (by
      intro z ρ y hy left r c d
      obtain rfl := List.mem_singleton.mp hy
      exact hU z t l hl ((henc t l).symm.trans left) r c d) u i j
  obtain ⟨hb, hcost⟩ := discWordBudget hu hs hX hy hc
  have hn : [encode t l].length ≤ k * (3 * 2^k) := by
    rw [List.length_singleton]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by positivity))
  have hcost' := hcost.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 10 * prec ≤ 10 * (2*prec) by linarith))
  have H := discWordLoss (Real.one_le_rpow (by norm_num) hs) hb hn hcost' hh
  have err := H.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show -30 * (2*prec) ≤ -50*prec by linarith))
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one] using err

end Q484.Criterion
#print axioms Q484.Criterion.jet_disc_letter
