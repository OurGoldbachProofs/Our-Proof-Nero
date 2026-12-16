import Q484.Quant.StationGridBounded
import Q484.Quant.LocalStationsEnvelope
namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open Q484.Local
open scoped Classical NumberField

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
theorem stationGridEnvelopeJetTrace {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (S : Set ((Fin k → Letter ι) → ℤ))
    (primes : Finset ℕ) (aux D : ℕ)
    {F A : Type} [Field F] [NumberField F]
    (height rows sizeN window copies : ℕ)
    (hd : 0 < (Fintype.card (sliceData height rows sizeN window)))
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (places : Finset (Ideal (RingOfIntegers F)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] [∀ v, CharZero (Kv v)]
    [∀ v, Algebra F (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
    (hdense : ∀ v, DenseRange (algebraMap F (Kv v)))
    (ultra : ∀ v, ∀ point y : Kv v, ‖point + y‖ ≤ max ‖point‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖algebraMap F (Kv v) a‖ ≤ 1 → a ∈ R v.val)
    (point : ∀ v, ι → Kv v)
    {State : Type} [Fintype State] [DecidableEq State] (y : ℝ)
    (p : ℕ) (waveH accuracy : ℝ)
    (source : (Fin (rows*window) × Bool) → ℤ → Matrix State State F)
    (perm : Ideal (𝓞 F) → Equiv.Perm State) (block rawBits waveRows d : ℕ)
    {Systems I J : Type} {groups ρ : ℕ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty Systems]
    {G : Type} [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
    [DecidablePred (pairedProlongation (F := F) G)]
    [hne : Nonempty (↥places × (ι → Fin (copies * ((0 + 1) * ((rows*window+2)*d)) + 1)) × (F →ₐ[G] ℂ))]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (waveA Hbudget : ℝ) (original : ∀ v, waveDomain rows window y → Matrix State State (Kv v))
    (mass : ℝ) (hmass : 0 ≤ mass) (hmassSmall : mass ≤ 10 * accuracy)
    (correctionCost : Matrix State State F → Prop)
    (raw : (Fin (rows*window) × Bool) → ℤ → Matrix State State (MvPolynomial ι F))
    (hg : gridWaveConclusion y places Kv p waveH accuracy source perm block rawBits waveRows d waveA Hbudget
      original point mass correctionCost raw)
    (bits : ℕ) (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F) (offset : Fin (rows*window) × Bool → Matrix State State F)
    (out : Matrix (sliceEndpoint height rows sizeN window) State F) (input : Matrix State (sliceEndpoint height rows sizeN window) F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hindex : ∀ t k, k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) :
    let emb := fun v => algebraMap F (Kv v)
    let shift := fun v t z => waveShear (perm v) (raw t z)
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    let major := ((2 : ℝ) ^ (2*mass)) ^ (rows*window + 2)
    (∀ v, (‖emb v (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^mass) →
    (∀ v (r : waveDomain rows window y) i j, ‖emb v (source r.1.1 r.1.2 i j)‖ ≤ (2 : ℝ)^mass) →
    (∀ v (r : waveDomain rows window y) i j, ‖(original v r -
      ((shift v.val r.1.1 r.1.2).map (MvPolynomial.map (emb v))).map (MvPolynomial.eval (point v))) i j‖ ≤
        (2 : ℝ)^(-40*accuracy)) →
    (∀ v (r : waveDomain rows window y) i j, ‖original v r i j‖ ≤ (2 : ℝ)^mass) →
    ∃ correction : Matrix State State F, correctionCost correction ∧
    ∃ lift : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix State State F,
      let op : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix State State (MvPolynomial ι F) :=
        fun v t z => shift v t z * (waveShear (perm v) correction).map MvPolynomial.C + (lift v t z).map MvPolynomial.C
      let poly := fun v t =>
        (∑ k ∈ waveIndices y, (MvPolynomial.C (w t k) : MvPolynomial ι F) • op v t (index t k)) + (offset t).map MvPolynomial.C
      let term := fun v => sliceMatrix (poly v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
      let deg := (rows*window+2)*d
      WaveOpEnvelope (m₀ := rows) (s₀ := window) y places p waveH accuracy block rawBits waveRows waveA Hbudget op ∧
      StationBoundedConditions (A := A) (G := G) (Z := Z) (Systems := Systems)
        (I := I) (J := J) (groups := groups) (ρ := ρ) τ U a f x Φ S primes aux D
        height rows sizeN window copies m q R places Kv emb major accuracy deg endpoint term := by
  intro emb shift ops endpoint major hbits hz ht horig
  obtain ⟨correction, hcorr, lift, henv, hdeg, hend⟩ :=
    selected_station_endpoints_envelope y places Kv ultra p waveH accuracy source perm
      block rawBits waveRows d waveA Hbudget original point mass hmass hmassSmall
      correctionCost raw hg bits index w offset out input hw hoff hout hi hindex hbits hz ht horig
  refine ⟨correction, hcorr, lift, ?_⟩
  intro op poly term deg
  refine ⟨henv, ?_⟩
  unfold StationBoundedConditions
  intro grid hinj ξ charge hcost hcharge hnorm hnodes hs loc hξ P diam delta cmp s cost u len C H γ ε scale data ideal δ
    hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY
    imag himag r
    hprecision φ χ mult sumSites powSites base hdiam hbase ho hbaseEq hP radius B₁ C₁ D₁
    hacc hrad hdegree cover hdisc coord hc X Y site gap hg0 hg1 he bad discBudget a₀ b₀ ha hy
    entryBound hentry hw₀ hw' hφ c matrixCorrection right left hcNorm hRank hCorrection hrightNorm hleftNorm hchain
    repeatCount hrep ψ mono add nonneg scalar bound htail herr htol hsmall size small budget
  have hb : 1 ≤ major := one_le_pow₀ (Real.one_le_rpow (by norm_num) (by positivity))
  exact actualStationBoundedJetTrace (G := G) (Z := Z) (Systems := Systems) (groups := groups) (ρ := ρ) (F := F) (A := A) (I := I) (J := J) τ U a f x Φ S primes aux D
    height rows sizeN window copies hd m q hm hq R frac places Kv emb hdense ultra hr
    deg endpoint term point grid hinj major accuracy hb hdeg hend ξ charge hcost hcharge hnorm hnodes hs loc hξ P diam delta cmp s cost u len C H γ ε scale data ideal δ
    hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY imag himag r
    hprecision φ χ mult sumSites powSites base hdiam hbase ho hbaseEq hP radius B₁ C₁ D₁
    hacc hrad hdegree cover hdisc coord hc X Y site gap hg0 hg1 he bad discBudget a₀ b₀ ha hy
    entryBound hentry hw₀ hw' hφ c matrixCorrection right left hcNorm hRank hCorrection hrightNorm hleftNorm hchain
    repeatCount hrep ψ mono add nonneg scalar bound htail herr htol hsmall size small budget

end Q484.Quant


