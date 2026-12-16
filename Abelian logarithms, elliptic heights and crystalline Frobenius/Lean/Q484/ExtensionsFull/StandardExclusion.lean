import Q484.ExtensionsFull.OrbitAsymptotic
import Q484.ExtensionsFull.ScaledOrbitGeneric
namespace Q484.ExtensionsFull
open Q484.NodeVary Q484.MovingCompare
open Q484.Upper Q484.Main Q484.Corners Q484.Stopping
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open NumberField MvPolynomial
open Q484.General Q484.Local
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Spectral IsDedekindDomain
set_option maxHeartbeats 24000000
def StandardExclusion (M j d J₀ k N total ℓ A e : ℕ) (β G : Type)
    [NeZero N] [Nonempty β] [Fintype β] [DecidableEq β] [Nonempty (Fin j)] [Group G] [Fintype G] [DecidableEq G]
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (R x a₀ power' widthExp massExp origExp finalExp rankConst η : ℝ)
    (degree₀ cc p fieldExp : ℕ) [Fact p.Prime] 
    (heightExp E nodeExp repExp localExp : ℝ) : Prop :=
    let s := total*ℓ
    let J := jetOrder M
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let H := Fintype.card Y
    ∀ {K : Type} [Field K] [NumberField K] {V : Type} [Fintype V] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (grid : Ideal (𝓞 K) → V → Fin size → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin size) → Finset (K →ₐ[ℚ] ℂ))
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (raw : Ξ × (Fin j × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (w : ↥(allSelections (Fin j) (β × Fin d)) → P₁ ⊕ (Fin j → β) → MvPolynomial V K)
    (χ : Fin j × β → G → G →* Kˣ) (ζ : K) (Q : Fin j × β → G → Fin d → ZMod N)
    (π : Ideal (𝓞 K) → G ≃* G),
    (∀ v₀ ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v₀ node →
      ∃ (Sg : AddSubgroup ((Fin j → Fin d) → ZMod N)) (B L : Fin j → Matrix (Fin d) (Fin d) ℂ)
        (direction : (Fin j → Fin d) → ℂ)
        (space : Submodule ℚ ((Fin j → Fin d) → ℚ)),
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^e) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^e) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^e) ∧
      Metric.infDist (WithLp.toLp 2 (globalFullTransform B direction) :
        EuclideanSpace ℂ (Fin j → Fin d)) (complexSpace space : Set _) ≤
          (2:ℝ)^(-precision a₀ M degree₀*R^power') ∧
      LocalizeRaw (Equiv.refl _) Sg P₀ φ.toRingHom
        (fun p => (raw p).map (eval (fun i => (grid v₀ i (node i) : K))))
        letter (fun l => boundedLetter M l.2) B direction
        (fun a b => eval (fun i => (grid v₀ i (node i) : K)) (w a b))
        (fun a i => (χ a i).comp (π v₀).symm.toMonoidHom) ζ Q
        ⌈precision a₀ M degree₀*R^widthExp⌉₊ ((2:ℝ)^(precision a₀ M degree₀*R^massExp))
        ((2:ℝ)^(precision a₀ M degree₀*R^origExp)) ((2:ℝ)^(-precision a₀ M degree₀*R^finalExp))
        (rankConst*R^(-30:ℝ)) ∧
      Sg.index = M ∧
      satisfies Sg degree₀ η space) →
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
      (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (maskCorr : Matrix X X K)
      (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (lift : Ideal (𝓞 K) → BoundedAlphabet ((Fin s × Bool) × (Fin j × β)) j M →
        Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (bad : ↥places → ℕ)
      (hπ : ∀ v ∈ places, ∀ j b, perm v (j,b) = (j,π v b))
      (hl : ∀ v : ↥places, ∀ i, (lift v.val i).rank ≤
        bad v * Fintype.card (JetIndex d J₀) + (1-U₀).rank + (1-corr).rank)
      (hc : (1-corr).rank * ⌊R⌋₊^29 ≤ 2*cc*Fintype.card (JetIndex d J₀ × G))
      (hb : ∀ v, bad v * ⌊R⌋₊^29 ≤ Fintype.card G)
      (hU : ((1-U₀).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(cc:ℝ)))
      (hm : ((1-maskCorr).rank:ℝ)*R^29 ≤ (Fintype.card X:ℝ)*(8*(cc:ℝ))),
    let r₁ := Fintype.card X / (8*A^500)
    let U := fun v i => waveShear (perm v) (raw i) * (waveShear (perm v) corr).map (MvPolynomial.C : K →+* MvPolynomial V K) + (boundedLift M lift v i).map (MvPolynomial.C : K →+* MvPolynomial V K)
    let P := movingMaskPolynomial P₀ full M J J₀ letter (movingBlocks P₀ full M J J₀ towerSign w χ ζ Q) maskCorr
    let letters := fun v => P (U v)
    let u := (A:ℝ)
    let t := A^100
    let amount := precision a₀ M degree₀
    let price := (2:ℝ)^(amount * R^(E+1))
    let localBound := (2:ℝ)^((M:ℝ)*R^localExp)
    let δ := (2:ℝ)^(-30*amount)
    let L := j*(3*2^j)
    let encode : Fin s × Bool → ((Fin j → ℤ) ⊕ Finset (Fin j)) → Ξ := fun t l => (t,l)
    ∀ (degree : ℕ)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M:ℝ)^fieldExp)
    (hL : (Fintype.card (V → Fin size):ℝ) ≤ (2:ℝ)^(nodeExp*u))

    (fw : Q484.Local.complexBallApproximation K)
    (hs : ∀ v ∈ places, v.IsMaximal)
    (Completion : ↥places → Type) [∀ v, NormedField (Completion v)]
    (embed : ∀ v, K →+* Completion v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (Completion v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 K)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v point, ‖embed v point‖ ≤ 1 → (prime v).valuation K point ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    (weight : ℝ) (hw₀ : (degree₀:ℝ)^(-a₀) / 2 ≤ weight)
    (hweight₀ : weight ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ))
    (rank bits heightU M₀ heightT : ℕ)
    (realLetters : Ξ → Matrix X X K)
    (digitsOf : Fin (total*ℓ) × Bool → ℤ → List Ξ)
    (u₀ : Fin (total*ℓ) × Bool → ℕ → ℤ)
    (weights : Fin (total*ℓ) × Bool → ℕ → K)
    (c : Fin (total*ℓ) × Bool → Matrix X X K)
    (out : Matrix (sliceEndpoint H total N ℓ) X K) (input : Matrix X (sliceEndpoint H total N ℓ) K)
    (hu : ∀ a b, b ∈ waveIndices x → |u₀ a b| ≤ (2:ℤ)^waveBit a * ⌊x^3/2⌋₊)
    (hmem : ∀ a z, ∀ q ∈ digitsOf a z, ∃ l, boundedLetter M l ∧ encode a l = q)
    (hrep : ∀ a z, |z| ≤ (2:ℤ)^waveBit a * ⌊x^3/2⌋₊ →
      ∃ f : Fin j → ℤ, digitsOf a z = (digitLetters M f).map (encode a))
    (hh : WholeHeight bits heightU M₀ heightT rank weights c out input)
    (hrank : ∀ a (τ : K →+* ℂ), ((c a).map τ).rank ≤ rank) (hcost : rank ≤ r₁),
    let ops := fun a => (∑ b ∈ waveIndices x, weights a b •
      ((digitsOf a (u₀ a b)).map realLetters).prod) + c a
    let original := Matrix.of fun rank s => readMatrix (sliceMatrix ops word out input) (rank,s)
    ∀
    (origDen : Ideal (𝓞 K)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : K →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (hOrig : n₀ ≤ (M:ℝ) * R^heightExp)
    (σ₀ : K →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (K →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (total*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H total N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (total*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H total N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-repExp) * (Module.finrank ℚ K : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ a b, |(grid v a b : ℝ)| ≤ gridBound)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hsize : t*((total*ℓ+2)*(L*degree)) < size)
    (point : ∀ v, V → Completion v)
    (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ localBound) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ localBound)
    (hw₁ : ∀ v a b, ‖embed v (weights a b)‖ ≤ localBound)
    (hc₀ : ∀ v a i j, ‖embed v (c a i j)‖ ≤ localBound)
    (hm₀ : ∀ v a l, boundedLetter M l → ∀ i j, ‖embed v (realLetters (encode a l) i j)‖ ≤ localBound)
    (heval : ∀ v a l, boundedLetter M l → ∀ i j, ‖embed v (realLetters (encode a l) i j) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (letters v.val (encode a l) i j))‖ ≤ δ)
    (mass : ℝ) (hmass₁ : 0 ≤ mass)
    (single : ∀ v ∈ places, ∀ a l, boundedLetter M l → ∀ i j,
      let f := letters v (encode a l) i j
      f.totalDegree ≤ degree ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ fieldExp ∈ f.support, ‖τ (f.coeff fieldExp)‖ ≤ mass)
    (common : Ideal (𝓞 K)) (den : ↥places → Ideal (𝓞 K)) (hcommon : common ≠ ⊥) (hden : ∀ v, den v ≠ ⊥)
    (dw : ∀ a b, IdealClears common (weights a b)) (dc : ∀ a i j, IdealClears (common^2) (c a i j))
    (do₀ : ∀ i j, IdealClears common (out i j)) (di : ∀ i j, IdealClears common (input i j))
    (de : ∀ v a l, boundedLetter M l → ∀ i j fieldExp,
      IdealClears (den v) ((letters v.val (encode a l) i j).coeff fieldExp)),
    ∀ (hpr : normalizedLogNorm common / Real.log 2 ≤ amount * R^(E+1))
    (hpd : ∀ v, normalizedLogNorm (den v) / Real.log 2 ≤ amount * R^(E+1))
    (hmass₀ : mass ≤ (2:ℝ)^(amount * R^E))
    (hgrid₀ : (degree:ℝ)*Real.logb 2 (max 1 gridBound) ≤ amount * R^E)
    (hcQ : (2:ℝ)^(2*heightU+2*M₀+heightT+1) ≤ price) (hmQ : (2:ℝ)^M₀ ≤ price), False

end Q484.ExtensionsFull

