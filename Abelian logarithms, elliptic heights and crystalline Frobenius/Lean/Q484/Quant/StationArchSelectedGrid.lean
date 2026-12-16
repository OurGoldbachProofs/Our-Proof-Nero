import Q484.Quant.StationActualArchScale
import Q484.Quant.StationActualArch
import Q484.Quant.StationSelectedGrid
open Q484.Compression
open Q484.Spectral
namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Q484.Main Q484.Stopping Q484.Upper Filter
open scoped Classical

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem station_arch_selected_grid {Base : Type} [Field Base] [NumberField Base]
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
    [NeZero sizeN] [Nonempty (sliceData height rows sizeN window)]
    {Y Col L : Type} [Fintype Y] [DecidableEq Y] [Fintype Col] [DecidableEq Col]
    [Field L] [NumberField L] [Algebra L F]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1)
    (basis : State ≃ Fin height × Y) (cols : (Fin rows → Fin sizeN) ↪ Col)
    (A : Matrix Y Col ℂ) (Rmat : Matrix Col Y ℂ)
    {b : ℝ}
    (hda : Rmat * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ b) (hd' : ∀ i k, ‖Rmat i k‖ ≤ b)
    (approx : Fin (rows*window) × Bool → ℤ → Matrix State State ℂ)
    {δ bound rankErr : ℝ} {M prec r T : ℕ}
    (hErr : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ((distinguishedLift basis (fullWaveTerm cols A Rmat t u) - approx t u).rank : ℝ) ≤ rankErr)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, ‖approx t u i j - σ₀ (source t u i j)‖ ≤ δ)
    (hM : (sizeN : ℝ)^rows * b ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * bound) ≤ 1 / 2^(prec+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + bound) ≤ 2^T)
    (hrank : ∀ t : Fin (rows*window) × Bool,
      height * ((8 * (1/y) * sizeN + 4 * (2 : ℝ)^(waveBit t)) *
          (sizeN : ℝ)^(rows-1)) +
          (waveIndices y).card * rankErr ≤ r)
    (hrd : r ≤ 2^U) (hbits : prec+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card State ≤ 2^(U/2)) (hn : rows*window+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ prec)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (hden : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears E (source t u i j))
    (hB : 0 ≤ bound) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →+* ℂ) i j, ‖τ (source t u i j)‖ ≤ bound),
    0 ≤ δ →
    ((rows*window+2 : ℕ) : ℝ) * (2 * bits + Real.logb 2 (Ideal.absNorm E : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ (m i : ℝ) * smoothR (m i)^(max c 0+2) →
    ∀ mass : ℝ, (bits : ℝ) ≤ mass → 2*mass ≤ (m i : ℝ) * smoothR (m i)^c →
    Fintype.card (sliceData height rows sizeN window) ≤ 2^U →
    ∃ index : Fin (rows*window) × Bool → ℕ → ℤ,
    ∃ w : Fin (rows*window) × Bool → ℕ → F,
    ∃ offset : Fin (rows*window) × Bool → Matrix State State F,
    ∃ out : Matrix (sliceEndpoint height rows sizeN window) State F,
    ∃ input : Matrix State (sliceEndpoint height rows sizeN window) F,
    (∀ t k, k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) ∧
    (∀ t (τ : F →+* ℂ), ((offset t).map τ).rank ≤ r) ∧
    (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k)) ∧
    (∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j)) ∧
    (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j)) ∧
    (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j)) ∧
    (∀ t k (τ : F →+* ℂ), ‖τ (w t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    (∀ t (τ : F →+* ℂ) j k, ‖τ (offset t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
      (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
    (∀ τ : F →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
    (∀ τ : F →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
    let emb := fun v => algebraMap F (receiveField F p place v)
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
    0 < (m i : ℝ) → 0 < q →
    copies * ((0+1)*deg) + 1 ≤ sampledIndex S primes aux ^ exponent →
    gridWaveConclusion y places (receiveField F p place) p waveH P source perm block rawBits waveRows d waveA Hbudget
      original point mass correctionCost raw →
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
      StationAfterSelection (hne := station_sample_nonempty F place G ι (copies*((0+1)*deg)))
        (A := A₀) (G := G) (Z := Z) (Systems := Systems)
        (I := I) (J := J) (groups := groups) (ρ := ρ) τ U₀ anchor f x Φ S primes aux exponent
        height rows sizeN window copies (m i) q P ((2:ℝ)^(-((U:ℝ)^380))) places deg term := by
  intro α
  filter_upwards [station_selected_grid (order := order) τ U₀ x p place h hk ha ht ht' l e B (max c 0+2),
    station_actual_arch_scale h k c,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hsel hscale hr
  intro anchor f Φ P q U copies F State _ _ _ _ _ fw hf height rows sizeN window y bits E hE source
    _ _ Y Col L _ _ _ _ _ _ _ σ₀ imag himag basis cols A Rmat b hda ha' hd' approx
    δ bound rankErr M prec r T hErr he hM hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx'
    hden hB hall hδ hb mass hbit hmass hwid
  obtain ⟨index,w,offset,out,input,hne,hindex,hR,hw,hoff,hout,hi,hsource,
    hw',hoff',hout',hi',herr,G₀,hG,hlog,hclear,hall'⟩ :=
    station_actual_arch σ₀ imag himag bits basis cols A Rmat hda ha' hd' y approx source hErr he
      hM hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx' E hE hden hB hall
  have hmass0 := (Nat.cast_nonneg bits).trans hbit
  have hbits' : (bits : ℝ) ≤ (m i : ℝ) * smoothR (m i)^c := by linarith
  have hwave := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ : bound ≤ δ + bound)
    (Nat.cast_nonneg (waveIndices y).card)).trans hsize
  obtain ⟨happrox,hend⟩ := hscale
    ((fun t => ∑ j ∈ waveIndices y, w t j • source t (index t j)) + offset)
    out input σ₀ hn hd hrd (by omega : 2*U+2*M+T+1+2 ≤ bits) hB hwave hbits' herr hall'
  have hm' := hmass.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ smoothR (m i) from hr)
      (show c ≤ max c 0+2 by linarith [le_max_left c (0:ℝ)])) (Nat.cast_nonneg _))
  refine ⟨index,w,offset,out,input,hindex,hR,hw,hoff,hout,hi,hw',hoff',hout',hi',?_⟩
  intro emb G Systems I J A₀ groups ρ _ _ _ _ _ _ _ _ _ _ _ Z _ _ S primes aux exponent d block rawBits waveRows
    waveH waveA Hbudget point original perm correctionCost raw places shift deg
  letI := station_sample_nonempty F place G ι (copies*((0+1)*deg))
  intro hmi hq hnodes hg hz ht0 horig
  exact hsel anchor f Φ fw hf y bits E hE source index w offset out input hw hoff hout hi hsource hb mass hmass0 hn hm'
    hwid σ₀ hne happrox hend
    (G := G) (Systems := Systems) (I := I) (J := J) (A₀ := A₀)
    (groups := groups) (ρ := ρ) (Z := Z) S primes aux exponent d block rawBits waveRows
    waveH waveA Hbudget point original perm correctionCost raw Fintype.card_pos hmi hq hnodes hbit hg hindex hz ht0 horig

end Q484.Quant

