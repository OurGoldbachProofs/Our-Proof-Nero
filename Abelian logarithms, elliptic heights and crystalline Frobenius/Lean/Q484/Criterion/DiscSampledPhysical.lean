import Q484.Criterion.DiscSampledLocal
import Q484.Criterion.DiscPhysicalScale
open NumberField IsDedekindDomain Q484.PositiveSection Q484.Division
namespace Q484.Criterion
open Q484.Readout Q484.Main Q484.General Q484.Compression Q484.Smooth Q484.Corners
open Q484.Upper Q484.Tensor Q484.Stopping MvPolynomial
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096

open Q484.Scales Filter

theorem discCastPower {x u : ℕ} (h : x ≤ 2^u) : (x : ℝ) ≤ (2:ℝ)^(u:ℝ) := by
  rw [Real.rpow_natCast]
  exact_mod_cast h

theorem discSampledPhysical {seq D : ℕ → ℕ} (scale : PaperScale seq D) (k : ℕ)
    {α A c : ℝ} (ha : 0 < α) (hc : max A 0 + 2 ≤ c) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u₀ := auxU k m
    let prec := precision α m (D i)
    let R := smoothR m
    let bound := (m:ℝ)*R^c
    (u₀:ℝ) ≤ bound ∧ 0 ≤ prec ∧ bound ≤ 10*prec ∧
    (∀ j : ℕ, j+1 ≤ u₀ →
      2*bound*((j:ℝ)+2)*(0+(0+1:ℝ)*(u₀^100:ℕ)+1) ≤ 29*prec) ∧
    ∀ (β : Type) [Fintype β] [DecidableEq β]
    (hβ : Fintype.card β = ⌈Q484.Scales.X m^3⌉₊)
    {F K L G Ξ : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    [NormedField L] [Algebra K L] [CharZero L] [Group G] [Fintype G] [DecidableEq G]
    {n d r N : ℕ} [NeZero N]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (τ : F →+* ℂ)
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
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (J J₀ : ℕ) (letter : Ξ → (Fin r → ℤ) ⊕ Finset (Fin r))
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
    (size : ℝ) (hs : 0 ≤ size) (hsize : size ≤ (m:ℝ)*R^A)
    (hcorr : corr = globalBlocks (fun _ : Subtype P₀ =>
          globalShiftJointField (RetainedBox full m J) (fun _ : Fin k × β => U₀)))
    (hr : letterRates p place size (fun l =>
      letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr))
    {small : ℝ} (hle : small ≤ size)
    {T : Type} (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hU : ∀ u, let ρ := algebraMap F (receiveField F p place u)
               ∀ t l, boundedLetter m l → ∀ r i j,
               localPair ((2:ℝ)^small) ((2:ℝ)^(-40*(2*prec))) (ρ ((Z₀ (encode t l,r) * U₀) i j))
                 (eval (x u) (MvPolynomial.map ρ (U u (encode t l,r) i j))))
    (hd : Fintype.card (Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) ≤ 2^u₀),
    let raw := fun l => letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr
    let letters := fun z : Ideal (𝓞 F) =>
      movingMaskPolynomial P₀ full m J J₀ letter (movingBlocks P₀ full m J J₀ s
        (movingDirection β (jetCoefficients F k a f ∘ targetWord k h)) χ ζ Q) corr
        (if hz : z ∈ primesOverFinset place (𝓞 F) then U ⟨z,hz⟩ else 0)
    ∀ u t (word : List Ξ), word.length ≤ k * (3 * 2^k) →
      (∀ l ∈ word, ∃ e, boundedLetter m e ∧ encode t e = l) → ∀ i j,
      localPair ((2:ℝ)^bound) ((2:ℝ)^(-40*prec))
        (algebraMap F (receiveField F p place u) ((word.map raw).prod i j))
        (eval (x u) (MvPolynomial.map (algebraMap F (receiveField F p place u))
          ((word.map (letters u.val)).prod i j))) := by
  filter_upwards [discPhysicalScale scale k ha hc] with i hi
  intro m u₀ prec R bound
  obtain ⟨hu,hp,hsmall,hbudget,hletter⟩ := hi
  refine ⟨hu,hp,hsmall,hbudget,?_⟩
  intro β _ _ hβ F K L G Ξ _ _ _ _ _ _ _ _ _ _ _ n d r N _ h τ p _ place _ _ σ x v hx a f hf
    P₀ _ _ full J J₀ letter s Z₀ w hw χ ζ Q corr U₀ U size hs hsize hcorr hr small hle T encode hU hd
  have hcard : Fintype.card (Fin k × Fin ⌈Q484.Scales.X (seq i)^3⌉₊) = Fintype.card (Fin k × β) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin ⌈Q484.Scales.X (seq i)^3⌉₊, hβ]
  have hn := hletter size hs hsize
  rw [hcard] at hn
  obtain ⟨hy,hc',hm⟩ := hn
  exact discSampledLocal β h τ p place σ x v hx a f hf P₀ full m J J₀ letter s Z₀ w hw χ ζ Q
    corr U₀ U size prec hs hcorr hr hle encode hU (u₀:ℝ) bound (Nat.cast_nonneg _) hp
    (discCastPower hd) hy hc' hm

end Q484.Criterion
