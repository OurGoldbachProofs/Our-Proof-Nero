import Q484.CompareFull.WeightedExpandedGrid
import Q484.CompareFull.PrincipalCondition
import Q484.CompareFull.PrincipalSize
import Q484.CompareFull.PrincipalError
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping
def ConditionedGrid (L : Type) [Field L] [NumberField L] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (vcount : ℕ) (b₀ cGrid : ℝ) (a : ℕ) (u q₀ c₁ T : ℝ) (i₀ : ℕ)
    (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)) → ((Fin k → Fin d) → ℂ) → Prop) : Prop :=
    let m := M i₀
    let N := m ^ k
    let s := gridS k m
    let β := Fin ⌈X m^3⌉₊
    let σ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let n := d^k*full.card
    let κ := Option (β × Fin d)
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    ∀ {H : ℕ} [NeZero N] {K I : Type} [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Field K] [NumberField K]
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) [Fintype S]
    (coord : Fin n ≃ ↥full × (Fin k → Fin d)) (h : (Fin k → Fin d) → ℂ)
    (hsampled : sampledBounds h m a N S)
    (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Multiplicative S))
    (key : Fin n ↪ (Fin k → κ))
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Multiplicative S) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ) (r : ℕ) (regs : ℕ)
    (B₀ B : ℝ) (hB₀ : 0 ≤ B₀) (hB : 1 ≤ B)
    (hregs : (regs:ℝ) ≤ (auxU k m:ℝ)^c₁)
    (hB₀' : B₀ ≤ 2^((m:ℝ)*smoothR m^q₀)) (hB' : B ≤ 2^((m:ℝ)*smoothR m^q₀))
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hH : 0 < H) (hdim : Fintype.card I ≤ 2^(auxU k m/2)) (hwidth : n*s+1 ≤ auxU k m)
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*smoothR m^u*Real.log 2)
    {Ω : Type} (single : Ω → Matrix I I K) (expand : Fin (n*s) × Bool → Ξ → List Ω)
    (hden : ∀ a i j, IdealClears den (single a i j))
    (hall : ∀ a (τ : K →+* ℂ) i j, ‖τ (single a i j)‖ ≤ (2:ℝ)^((m:ℝ)*smoothR m^u))
    (hexpand : ∀ t l, boundedLetter m l → (expand t (encode t l)).length ≤ k ∧
      Z (encode t l) = ((expand t (encode t l)).map single).prod),
    let ε := (2:ℝ)^(-((m:ℝ)*smoothR m^T))
    let δ := (regs:ℝ)*ε*(B₀+ε)^(regs-1)
    let H₀ := fun (r : ↥full) (p : Fin n) => if (coord p).1 = r then h (coord p).2 else 0
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key (globalLabelValue S coord) H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => (C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t : Matrix I I ℂ)
    m * Fintype.card (Multiplicative S) = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ)/Fintype.card I ≤ (smoothR m^18)⁻¹ →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    let scale := (m:ℝ)*(D i₀)^(2*exponent d k)
    let radius := smoothR m
    let sz := ⌊scale*radius^cGrid⌋₊+1
    ∀ (Vars : Type) [Fintype Vars] [DecidableEq Vars] (d₁ : ℕ)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (hcard : Fintype.card Vars = vcount)
    (fw : Q484.Local.complexBallApproximation K)
    (places : Finset (Ideal (𝓞 K)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, K →+* Kv v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (Kv v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 K)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation K x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    (w : ℝ) (hw₀ : (D i₀:ℝ)^(-exponent d k) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ))
    (reps : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (replacement : Ideal (𝓞 K) → Ω → Matrix I I (MvPolynomial Vars K))
    (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hdegree : (d₁:ℝ) ≤ scale * radius^b₀)
    (degree : ∀ v ∈ places, ∀ a i j, (replacement v a i j).totalDegree ≤ d₁)
    (point : ∀ v, Vars → Kv v)
    (hZ : ∀ v l a b, ‖embed v (single l a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^(z+1)))
    (he : ∀ v l a b, ‖embed v (single l a b) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (replacement v.val l a b))‖ ≤
      (2:ℝ)^(-30*scale))
    (sampleSize : ∀ v ∈ places, ∀ i : Vars → Fin sz,
      let letters₁ := fun a => (replacement v a).map (MvPolynomial.eval (fun b => (grid v b (i b) : K)))
      ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ normalizedLogNorm J ≤ (scale*radius^z)*Real.log 2 ∧
        (∀ l a b, IdealClears J (letters₁ l a b)) ∧
        ∀ (φ : K →ₐ[ℚ] ℂ) l a b, ‖φ (letters₁ l a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ)
        (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
        let y := weightedSampleDirection φ tensor (fun a => grid v a (i a)) U
        let Z₁ := fun a => (replacement v a).map
          (MvPolynomial.eval (fun b => (grid v b (i b) : K)))
        LocalizedLetters (D i₀) E₀ (some accuracy) power K₀ C₀ S g y
          φ.toRingHom I Z₁ H n N s ∧
        test (relabelGroup g S) y), False


theorem conditionedGridByTest {L : Type} [Field L] [NumberField L]
    (imag : L) (himag : imag^2 = -1)
    {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {p : ℕ} [Fact p.Prime] {e₁ power : ℕ} {E₀ z K₀ C₀ ηWeight accuracy : ℝ}
    (a : ℕ) (u q₀ c₁ T : ℝ) (hT : max q₀ 1 + 3 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z)
    (hz : 41 ≤ z) {vcount : ℕ} {b₀ cGrid : ℝ} :
    ∀ᶠ i in atTop,
    ∀ (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i ^ k)) → ((Fin k → Fin d) → ℂ) → Prop),
    WeightedExpandedGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid i test →
    ConditionedGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a u q₀ c₁ T i test := by
  have scale := floor_scale hm hd hr hl
  have hk' : 0 < k := by omega
  filter_upwards [principalCondition scale hk hdim a z (by linarith),
    principalSize scale hk' hu, principalError scale hk' q₀ c₁ hT] with i cond size err test est
  unfold ConditionedGrid
  intro m N s β σ full n κ J H nz K I _ _ W _ _ _ _ S _ coord h hsampled idx e key rest b
    U V huv hvu _ _ σ₀ r regs B₀ B hB₀ hB hregs hB₀' hB' Ξ Z encode
    hH hdim hwidth den hne hlog Ω single expand hden hall hexpand ε δ H₀ e₀ C R q P
    hm' hi hr' hP hsplit scale' radius sz Vars _ _ d₁ hfield hcard fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    reps hsep hweight replacement grid hinj hdegree degree point hZ he sampleSize tensor node
  obtain ⟨hn,hW,hWcap,f,A,D₁,hda,hA,ha,hd'⟩ := cond coord S h hsampled
  obtain ⟨hδ,hε⟩ := err hdim hregs hB₀ hB₀' hB hB'
  obtain ⟨hsize,hlog'⟩ := size hdim hlog
  obtain ⟨hd₀,hall₀⟩ := principalLetters single expand encode Z hden hall hexpand
  have hR : 1 ≤ smoothR m := Real.one_le_rpow (by norm_num) (sq_nonneg _)
  have hcost : (m:ℝ)*smoothR m^u ≤ (m:ℝ)*smoothR m^z :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Nat.cast_nonneg _)
  refine est W full idx e key (globalLabelValue S coord) H₀ rest b f A D₁ hda hA U V huv hvu σ₀
    r B δ hB hδ Z encode ha hd' hW hH hn hdim hwidth (den^k) (pow_ne_zero _ hne)
    (by positivity) hd₀ hall₀ hsize hlog' hε rfl hm' hi hr' hP hsplit hWcap ?_
    Vars d₁ hfield hcard fw places hnePlaces hs₁ Kv embed hdense prime hprime compat hn0 hover hnorm hint hunit
    w hw₀ hweight₀ single expand hexpand den hne
    (hlog.trans (mul_le_mul_of_nonneg_right hcost (Real.log_pos (by norm_num)).le)) hden
    (fun φ l i j => (hall l φ.toRingHom i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost))
    reps hsep hweight replacement grid hinj hdegree degree point hZ he sampleSize S tensor node
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Nat.cast_nonneg _)

theorem conditionedGridComparison (B : Type) [Field B] [NumberField B]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (z ηWeight : ℝ) (hz : 41 ≤ z) (hηWeight : 0 ≤ ηWeight)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (a : ℕ) (u q₀ c₁ T : ℝ) (hT : max q₀ 1 + 3 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (η₀ E₀ c K₀ C₀ : ℝ),
    0 < η₀ → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (vcount : ℕ) (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    ConditionedGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a u q₀ c₁ T j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    ConditionedGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a u q₀ c₁ T j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  obtain ⟨accuracy,hpos,run⟩ := weightedExpandedGridComparison B imag himag hm hd hr hl hk hdim p e
    z ηWeight hz hηWeight targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  obtain ⟨t,ht,run'⟩ := run power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  refine ⟨t,ht,?_⟩
  intro b hb hlog
  have bridge := conditionedGridByTest imag himag hm hd hr hl hk hdim
    (p := p) (e₁ := e) (power := power) (E₀ := E₀) (K₀ := K₀) (C₀ := C₀)
    (ηWeight := ηWeight) (accuracy := accuracy) a u q₀ c₁ T hT hu huz hz (vcount := vcount) (b₀ := b₀) (cGrid := cGrid)
  filter_upwards [run' hb hlog, bridge] with j ex use₁
  constructor
  · exact use₁ (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ex.1
  · exact use₁ (fun S y => Four S (D j) (b j) (M j) y) ex.2

#print axioms conditionedGridComparison
end Q484.CompareFull


