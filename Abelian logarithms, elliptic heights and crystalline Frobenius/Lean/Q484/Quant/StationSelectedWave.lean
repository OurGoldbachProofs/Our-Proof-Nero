import Q484.Quant.StationSelectedGrid
import Q484.Quant.StationReceiveWave
open Q484.Mixed
open Q484.Spectral
namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Criterion Q484.Readout Q484.Division Q484.Local Q484.Smooth
open Q484.Scales Q484.Tensor Q484.Main Q484.Stopping Q484.Upper Filter
open scoped Classical

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
def SelectedWaveAt {Base : Type} [Field Base] [NumberField Base]
    {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    {order : ℕ} (τ : ℂ) (U₀ : Matrix ι ι ℂ) (anchor : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K) (Φ : PowerSpace ι order →L[ℂ] ℂ)
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      {F Row Drow : Type} [Field F] [NumberField F] [Algebra Base F]
        [AddCommGroup Row] [Nonempty Row] [Fintype Row] [DecidableEq Row]
        [Fintype Drow] [DecidableEq Drow] [Nonempty Drow]
        {C : Type} [NormedField C] [CompleteSpace C] [Algebra Base C]
    (B c P : ℝ) (l e q U copies M : ℕ) : Prop :=
      ∀ fw : complexBallApproximation F,
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((M ^ l : ℕ) : ℝ)^e →
      ∀ {height rows sizeN window : ℕ} (y : ℝ) (bits : ℕ) (E : Ideal (𝓞 F)) (hE : E ≠ ⊥)
    (source : (Fin (rows*window) × Bool) → ℤ → Matrix (Row × Drow) (Row × Drow) F)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix (Row × Drow) (Row × Drow) F)
    (out : Matrix (sliceEndpoint height rows sizeN window) (Row × Drow) F)
    (input : Matrix (Row × Drow) (sliceEndpoint height rows sizeN window) F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hden : ∀ (t : Fin (rows*window) × Bool) (u : ℤ), |u| ≤ (2 : ℤ)^(waveBit (m := rows) (s := window) t) * ⌊y^3/2⌋₊ →
      ∀ r s, IdealClears E (source t u r s))
    (hindex : ∀ (t : Fin (rows*window) × Bool) (k : ℕ), k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit (m := rows) (s := window) t) * ⌊y^3/2⌋₊),
    ((rows*window+2 : ℕ) : ℝ) * (2 * bits + Real.logb 2 (Ideal.absNorm E : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ (M : ℝ) * smoothR (M)^c →
    ∀ mass : ℝ, 0 ≤ mass → rows*window+1 ≤ U → 2*mass ≤ (M : ℝ) * smoothR (M)^c →
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    let width := Fintype.card (sliceData height rows sizeN window)
    width ≤ 2^U →
    ∀ (σ₀ : F →ₐ[ℚ] ℂ), conjEmbedding σ₀ ≠ σ₀ →
    (∀ u v, ‖stationIdentity u v - σ₀ (stationMatrix endpoint u v)‖ ≤ (2:ℝ)^(-((U:ℝ)^400))) →
    (∀ (σ : F →ₐ[ℚ] ℂ) i₁ j, ‖σ (endpoint i₁ j)‖ ≤ (2:ℝ)^((M:ℝ)*smoothR (M)^c)) →
    ∀ {G Systems I J A₀ : Type} {groups ρ : ℕ}
      [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
      [DecidablePred (pairedProlongation (F := F) G)]
      [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty Systems]
      {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
      (S : Set ((Fin order → Letter ι) → ℤ)) (primes : Finset ℕ) (aux exponent : ℕ)
      (d : ℕ) (waveH : ℝ)
    (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[Base] C)
    (hnorm : ‖(p : C)‖ = (p : ℝ)⁻¹)
    (hcompat : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → (vPrime (NeZero.ne place) v).valuation F a ≤ 1)
    (xp : ∀ v, ι → closureField (σ v))
    (values : ∀ v, waveDomain rows window y → Matrix (Row × Drow) (Row × Drow) (closureField (σ v)))
    (packets : waveDomain rows window y → Matrix (Row × Drow) (Row × Drow) (MvPolynomial ι F))
    (permAt : ↥(primesOverFinset place (𝓞 F)) → Equiv.Perm (Row × Drow))
    (hblock : ∀ u i j, i.1 ≠ j.1 → packets u i j = 0)
    (selected : Finset Row) (hsel : selected.Nonempty) (n rawBits waveRows : ℕ) (hlen : n ^ 2 ≤ selected.card)
    (Hrow : ℝ) (hh : 0 ≤ Hrow) (hb : ballThreshold F + selected.card * Hrow ≤ rawBits * Real.log 2)
    (finBound : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u : waveDomain rows window y, ∃ k r d,
      (letterRaw packets u.1.1 u.1.2 (i,k) (i,r)).coeff d = z) Hrow)

    (good : FinitePlace F → Row → Prop) (good' : InfinitePlace F → Row → Prop)
    (hc : ∀ l x, (selected.filter fun y => ¬ good l (x+y)).card ≤ waveRows)
    (hc' : ∀ l x, (selected.filter fun y => ¬ good' l (x+y)).card ≤ waveRows)
    (reg : ∀ (l : FinitePlace F) (u : waveDomain rows window y) d i, good l i → ∀ k r,
      l ((letterRaw packets u.1.1 u.1.2 (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ finBound l)
    (reg' : ∀ (l : InfinitePlace F) (u : waveDomain rows window y) d i, good' l i → ∀ k r,
      ‖l.embedding ((letterRaw packets u.1.1 u.1.2 (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l)

    (boundExp Hbudget : ℝ) (hA : 0 ≤ boundExp)
    (hcst : 1 + waveRows * (((selected.card : ℝ) + 1)^waveRows * (((selected.card : ℝ) + 1)^waveRows + 1)) ≤ (2 : ℝ) ^ boundExp)
    (hb' : ∀ w, 0 ≤ finBound w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ r, coefficientCost r finBound aa ≤ Hbudget)
    (hR : (2 : ℝ)^mass * max 1 ((selected.card.factorial : ℝ)^waveRows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^waveH)
    (hpad : (E.absNorm : ℝ) ≤ (2:ℝ)^mass)
    (hwave : ∀ v u i j, (packets u i j).totalDegree ≤ d ∧
      ‖(values v u - ((waveShear (permAt v) (packets u)).map
        (MvPolynomial.map (closureFieldMap (σ v)).toRingHom)).map (MvPolynomial.eval (xp v))) i j‖ ≤
        (2:ℝ)^(-40 * P) ∧ ‖values v u i j‖ ≤ (2:ℝ)^mass),
    let places := primesOverFinset place (𝓞 F)
    let perm : Ideal (𝓞 F) → Equiv.Perm (Row × Drow) := letterPermutation places permAt
    let raw : Fin (rows*window) × Bool → ℤ → Matrix (Row × Drow) (Row × Drow) (MvPolynomial ι F) := letterRaw packets
    let shift := fun v t z => waveShear (perm v) (raw t z)
    let deg := (rows*window+2)*d
    0 < width → 0 < (M : ℝ) → 0 < q →
    copies * ((0+1)*deg) + 1 ≤ sampledIndex S primes aux ^ exponent →
    (bits : ℝ) ≤ mass →
    ∃ iso : ∀ v, receiveField F p place v ≃+* closureField (σ v),
    ∃ point : ∀ v, ι → receiveField F p place v,
    ∃ original : ∀ v, waveDomain rows window y → Matrix (Row × Drow) (Row × Drow) (receiveField F p place v),
    (∀ v, Isometry (iso v) ∧
      (∀ t : F, iso v (algebraMap F (receiveField F p place v) t) = closureFieldMap (σ v) t) ∧
      iso v ∘ point v = xp v ∧ ∀ u, (original v u).map (iso v) = values v u) ∧
    ∃ correction : Matrix (Row × Drow) (Row × Drow) F,
      (1 - correction).rank * n ≤ 2 * waveRows * Fintype.card (Row × Drow) ∧
    ∃ lift : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix (Row × Drow) (Row × Drow) F,
      let op : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix (Row × Drow) (Row × Drow) (MvPolynomial ι F) :=
        fun v t z => shift v t z * (waveShear (perm v) correction).map MvPolynomial.C + (lift v t z).map MvPolynomial.C
      let poly := fun v t =>
        (∑ k ∈ waveIndices y, (MvPolynomial.C (w t k) : MvPolynomial ι F) • op v t (index t k)) + (offset t).map MvPolynomial.C
      let term := fun v => sliceMatrix (poly v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
      WaveOpEnvelope (m₀ := rows) (s₀ := window) y places p waveH P selected.card rawBits waveRows boundExp Hbudget op ∧
      StationAfterSelection (hne := station_sample_nonempty F place G ι (copies*((0+1)*deg)))
        (A := A₀) (G := G) (Z := Z) (Systems := Systems)
        (I := I) (J := J) (groups := groups) (ρ := ρ) τ U₀ anchor f x Φ S primes aux exponent
        height rows sizeN window copies (M) q P ((2:ℝ)^(-((U:ℝ)^380))) places deg term

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem station_selected_wave {Base : Type} [Field Base] [NumberField Base]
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
      ∀ {F Row Drow : Type} [Field F] [NumberField F] [Algebra Base F]
        [AddCommGroup Row] [Nonempty Row] [Fintype Row] [DecidableEq Row]
        [Fintype Drow] [DecidableEq Drow] [Nonempty Drow]
        {C : Type} [NormedField C] [CompleteSpace C] [Algebra Base C],
      SelectedWaveAt (F := F) (Row := Row) (Drow := Drow) (C := C) τ U₀ anchor f x Φ p place
        B c P l e q U copies (m i) := by
  intro α
  filter_upwards [station_selected_grid (order := order) τ U₀ x p place h hk ha ht ht' l e B c] with i hgrid
  intro anchor f Φ P q U copies F Row Drow _ _ _ _ _ _ _ _ _ _ C _ _ _
  unfold SelectedWaveAt
  intro fw hf height rows sizeN window y bits E hE
    source index w offset out input hw hoff hout hi hden hindex hb mass hm hr hmass
    ops endpoint width hwid σ₀ hne happrox hsize
  intro G Systems I J A₀ groups ρ _ _ _ _ _ _ _ _ _ _ _ Z _ _ S primes aux exponent d waveH
    σ hnorm hcompat xp values packets permAt hblock selected hsel n rawBits waveRows hlen
    Hrow hh hbrow finBound aa hrow good good' hc hc' reg reg' boundExp Hbudget hA hcst hb' haa hbudget
    hR hpad hwave places perm raw shift deg
  letI := station_sample_nonempty F place G ι (copies*((0+1)*deg))
  intro hd hmi hq hnodes hbits
  have hP : 0 ≤ P := by unfold P precision; positivity
  obtain ⟨iso,point,original,he,hg,hz,ht0,horig⟩ :=
    station_receive_wave (m₀ := rows) (s₀ := window) (F := F) (I := Row) (Drow := Drow) (V := ι) p place y source E hE hden d waveH P hP σ hnorm hcompat xp values
      packets permAt hblock selected hsel n rawBits waveRows hlen fw Hrow hh hbrow finBound aa
      hrow good good' hc hc' reg reg' boundExp Hbudget hA hcst hb' haa hbudget mass hm hR hpad hwave
  refine ⟨iso,point,original,he,?_⟩
  exact hgrid anchor f Φ (F := F) (State := Row × Drow) fw hf y bits E hE source index w offset out input hw hoff hout hi
    (fun t j hj => hden t _ (hindex t j hj)) hb mass hm hr hmass hwid σ₀ hne happrox hsize
    (G := G) (Systems := Systems) (I := I) (J := J) (A₀ := A₀) (groups := groups)
    (ρ := ρ) (Z := Z) S primes aux exponent d selected.card rawBits waveRows waveH boundExp Hbudget
    point original perm (fun M => (1 - M).rank * n ≤ 2 * waveRows * Fintype.card (Row × Drow))
    raw hd hmi hq hnodes hbits hg hindex hz ht0 horig

end Q484.Quant
