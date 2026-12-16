import Q484.Quant.StationGridEnvelope
import Q484.Quant.StationAfterSelection
open Q484.Spectral
namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Q484.Main Q484.Stopping Q484.Upper Filter
open scoped Classical

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem station_selected_grid {Base : Type} [Field Base] [NumberField Base]
    {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    {order : ℕ} (τ : ℂ) (U₀ : Matrix ι ι ℂ) (x : ι → K)
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {θ a : ℝ} (ha : 0 < a) (ht : 0 < θ) (ht' : θ < 1) (l e : ℕ) (B c : ℝ) :
    let α := θ*a/2
    ∀ᶠ i in atTop,
      ∀ (anchor : ι → ℤ) (f : MvPolynomial ι ℚ) (Φ : PowerSpace ι order →L[ℂ] ℂ),
      let P := precision ((a+α)/2) (m i) (D i)
      let q := upperQ α (m i) (D i)
      let U := auxU k (m i)
      let copies := U^100
      ∀ {F State : Type} [Field F] [NumberField F] [Algebra Base F] [Fintype State] [DecidableEq State],
      ∀ fw : complexBallApproximation F,
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ l : ℕ) : ℝ)^e →
      ∀ {height rows sizeN window : ℕ} (y : ℝ) (bits : ℕ) (E : Ideal (𝓞 F)) (hE : E ≠ ⊥)
    (source : (Fin (rows*window) × Bool) → ℤ → Matrix State State F)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix State State F)
    (out : Matrix (sliceEndpoint height rows sizeN window) State F)
    (input : Matrix State (sliceEndpoint height rows sizeN window) F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hsource : ∀ t k, k ∈ waveIndices y → ∀ i j,
      IdealClears E (source t (index t k) i j)),
    ((rows*window+2 : ℕ) : ℝ) * (2 * bits + Real.logb 2 (Ideal.absNorm E : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ (m i : ℝ) * smoothR (m i)^c →
    ∀ mass : ℝ, 0 ≤ mass → rows*window+1 ≤ U → 2*mass ≤ (m i : ℝ) * smoothR (m i)^c →
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    let A := stationTensor copies endpoint
    let major := ((2:ℝ)^(2*mass))^(rows*window+2)
    let emb := fun v => algebraMap F (receiveField F p place v)
    let width := Fintype.card (sliceData height rows sizeN window)
    let Y := identityPower (rows*window) width copies ∘ streamEntries (rows*window) width copies
    width ≤ 2^U →
    ∀ (σ₀ : F →ₐ[ℚ] ℂ), conjEmbedding σ₀ ≠ σ₀ →
    (∀ u v, ‖stationIdentity u v - σ₀ (stationMatrix endpoint u v)‖ ≤ (2:ℝ)^(-((U:ℝ)^400))) →
    (∀ (σ : F →ₐ[ℚ] ℂ) i₁ j, ‖σ (endpoint i₁ j)‖ ≤ (2:ℝ)^((m i:ℝ)*smoothR (m i)^c)) →
    ∀ {G Systems I J A₀ : Type} {groups ρ : ℕ}
      [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
      [DecidablePred (pairedProlongation (F := F) G)]
      [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty Systems]
      {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
      (S : Set ((Fin order → Letter ι) → ℤ)) (primes : Finset ℕ) (aux exponent : ℕ)
      (d block rawBits waveRows : ℕ) (waveH waveA Hbudget : ℝ)
      (point : ∀ v, ι → receiveField F p place v)
      (original : ∀ v, waveDomain rows window y → Matrix State State (receiveField F p place v))
      (perm : Ideal (𝓞 F) → Equiv.Perm State)
      (correctionCost : Matrix State State F → Prop)
      (raw : (Fin (rows*window) × Bool) → ℤ → Matrix State State (MvPolynomial ι F)),
    let places := primesOverFinset place (𝓞 F)
    let shift := fun v t z => waveShear (perm v) (raw t z)
    let deg := (rows*window+2)*d
    letI := station_sample_nonempty F place G ι (copies*((0+1)*deg))
    0 < width → 0 < (m i : ℝ) → 0 < q →
    copies * ((0+1)*deg) + 1 ≤ sampledIndex S primes aux ^ exponent →
    (bits : ℝ) ≤ mass →
    gridWaveConclusion y places (receiveField F p place) p waveH P source perm block rawBits waveRows d waveA Hbudget
      original point mass correctionCost raw →
    (∀ t k, k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) →
    (∀ v (r : waveDomain rows window y) i j, ‖emb v (source r.1.1 r.1.2 i j)‖ ≤ (2 : ℝ)^mass) →
    (∀ v (r : waveDomain rows window y) i j, ‖(original v r -
      ((shift v.val r.1.1 r.1.2).map (MvPolynomial.map (emb v))).map (MvPolynomial.eval (point v))) i j‖ ≤
        (2 : ℝ)^(-40*P)) →
    (∀ v (r : waveDomain rows window y) i j, ‖original v r i j‖ ≤ (2 : ℝ)^mass) →
    ∃ correction : Matrix State State F, correctionCost correction ∧
    ∃ lift : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix State State F,
      let op : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix State State (MvPolynomial ι F) :=
        fun v t z => shift v t z * (waveShear (perm v) correction).map MvPolynomial.C + (lift v t z).map MvPolynomial.C
      let poly := fun v t =>
        (∑ k ∈ waveIndices y, (MvPolynomial.C (w t k) : MvPolynomial ι F) • op v t (index t k)) + (offset t).map MvPolynomial.C
      let term := fun v => sliceMatrix (poly v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
      WaveOpEnvelope (m₀ := rows) (s₀ := window) y places p waveH P block rawBits waveRows waveA Hbudget op ∧
      StationAfterSelection (A := A₀) (G := G) (Z := Z) (Systems := Systems)
        (I := I) (J := J) (groups := groups) (ρ := ρ) τ U₀ anchor f x Φ S primes aux exponent
        height rows sizeN window copies (m i) q P ((2:ℝ)^(-((U:ℝ)^380))) places deg term := by
  intro α
  filter_upwards [station_original_ideal_select p place h hk ha ht ht' l e B c] with i hsel
  intro anchor f Φ P q U copies F State _ _ _ _ _ fw hf height rows sizeN window y bits E hE source index w offset out input
    hw hoff hout hi hsource hb mass hm hr hmass ops endpoint emb width hwid σ₀ hne happrox hsize
  obtain ⟨hmass',ξ,charge,hc,hch,hn,hshift,herr⟩ :=
    hsel fw hf y bits E hE source index w offset out input hw hoff hout hi hsource hb mass hm hr hmass
      hwid σ₀ hne happrox hsize
  intro G Systems I J A₀ groups ρ _ _ _ _ _ _ _ _ _ _ _ Z _ _ S primes aux exponent d block rawBits waveRows
    waveH waveA Hbudget point original perm correctionCost raw places shift deg
  letI := station_sample_nonempty F place G ι (copies*((0+1)*deg))
  intro hd hmi hq hnodes hbits hg hindex hz ht0 horig
  obtain ⟨hinj,hbit,_⟩ := station_receive F place p ι (copies*((0+1)*deg)+1) bits mass hbits
  obtain ⟨correction,hcorr,lift,henv,hcond⟩ :=
    stationGridEnvelopeJetTrace (G := G) (Z := Z) (Systems := Systems) (groups := groups)
      (ρ := ρ) (F := F) (A := A₀) (I := I) (J := J) τ U₀ anchor f x Φ S primes aux exponent
      height rows sizeN window copies hd (m i) q hmi hq (nodeRing F) (nodeRing_frac F) places
      (receiveField F p place) (receive_dense F p place) (receive_ultra F p place) (receive_hr F p place)
      point y p waveH P source perm block rawBits waveRows d waveA Hbudget original mass hm hmass'
      correctionCost raw hg bits index w offset out input hw hoff hout hi hindex hbit hz ht0 horig
  refine ⟨correction,hcorr,lift,?_⟩
  intro op poly term
  refine ⟨henv, ?_⟩
  exact station_after_selection (A := A₀) (G := G) (Z := Z) (Systems := Systems)
    (I := I) (J := J) (groups := groups) (ρ := ρ) τ U₀ anchor f x Φ S primes aux exponent
    height rows sizeN window copies (m i) q (nodeRing F) places (receiveField F p place)
    emb (((2:ℝ)^(2*mass))^(rows*window+2)) P deg endpoint term _ (discCover_of_fw fw) hinj ξ charge hc hch hn hnodes
    (receive_places_maximal F place) (nodeRing_loc F) hshift herr hcond

end Q484.Quant
