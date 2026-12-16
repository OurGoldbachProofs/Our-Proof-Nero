import Q484.CompareFull.ExpandDigits
import Q484.CompareFull.WeightedGrid
import Q484.CompareFull.Joint
import Q484.CompareFull.PrincipalBits
import Q484.CompareFull.PrincipalPadic
import Q484.CompareFull.Four
import Q484.CompareFull.PrincipalAssembly
import Q484.CompareFull.Initial
import Q484.CompareFull.Height
import Q484.CompareFull.Wave
import Q484.CompareFull.Localized
import Q484.CompareFull.PrincipalNumerics
import Q484.CompareFull.Galois
import Q484.CompareFull.Physical
import Q484.OnePlaceFull.SingleSize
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
set_option maxRecDepth 16384


open NumberField

def WeightedExpandedGrid (L : Type) [Field L] [NumberField L] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (vcount : ℕ) (b₀ cGrid : ℝ) (i₀ : ℕ)
    (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)) → ((Fin k → Fin d) → ℂ) → Prop) : Prop :=
    let m := M i₀
    let N := m ^ k
    let s := gridS k m
    ∀ {H n J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D₁ : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D₁ * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {Wexp budget : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^Wexp)
    (hd : ∀ i j, ‖D₁ i j‖ ≤ (2:ℝ)^Wexp)
    (hW : 0 ≤ Wexp) (hH : 0 < H) (hn : 0 < n)
    (hdim : Fintype.card I ≤ 2^(auxU k m/2)) (hwidth : n*s+1 ≤ auxU k m)
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥) {size : ℝ} (hs : 0 ≤ size)
    (hden : ∀ t l, boundedLetter m l → ∀ i j, IdealClears den (Z (encode t l) i j))
    (hall : ∀ t l, boundedLetter m l → ∀ (τ : K →+* ℂ) i j, ‖τ (Z (encode t l) i j)‖ ≤ size)
    (hsize : ((Fintype.card I : ℝ) * size + 1)^(k * (3 * 2^k)) ≤ (2:ℝ)^budget)
    (hlog : ((k * (3 * 2^k) : ℕ):ℝ) * normalizedLogNorm den ≤ budget * Real.log 2)
    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤
            1 / (2:ℝ)^(gridP (auxU k m) ⌊Wexp⌋₊ + auxU k m + 2)),

    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ)/Fintype.card I ≤ (smoothR m^18)⁻¹ →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    Wexp ≤ (m:ℝ) * smoothR m ^ (z-1) → budget ≤ (m:ℝ) * smoothR m ^ (z-1) →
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
    {Ω : Type} (single : Ω → Matrix I I K) (expand : Fin (n*s) × Bool → Ξ → List Ω)
    (hexpand : ∀ t l, boundedLetter m l → (expand t (encode t l)).length ≤ k ∧
      Z (encode t l) = ((expand t (encode t l)).map single).prod)
    (den₀ : Ideal (𝓞 K)) (hne₀ : den₀ ≠ ⊥)
    (hdenCost : normalizedLogNorm den₀ ≤ ((m:ℝ)*radius^z)*Real.log 2)
    (hzden : ∀ l a b, IdealClears den₀ (single l a b))
    (hzall : ∀ (φ : K →ₐ[ℚ] ℂ) l a b, ‖φ (single l a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^z))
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
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀^k)))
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


theorem weightedExpandedGridByTest {L : Type} [Field L] [NumberField L]
    (imag : L) (himag : imag^2 = -1)
    {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {p : ℕ} [Fact p.Prime] {e₁ power : ℕ} {E₀ z K₀ C₀ ηWeight accuracy η : ℝ}
    (hz : 41 ≤ z) {vcount : ℕ} {b₀ cGrid : ℝ} :
    ∀ᶠ i in atTop,
    ∀ (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i ^ k)) → ((Fin k → Fin d) → ℂ) → Prop),
    weightedGridExcluded L M D k (exponent d k) p e₁ (z+1) (z+1) ηWeight accuracy d (k*(k*(3*2^k))) power
      η E₀ z K₀ C₀ (fun i => (gridZ (M i))⁻¹) vcount b₀ cGrid i test →
    WeightedExpandedGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid i test := by
  have scale₀ := floor_scale hm hd hr hl
  have hk' : 0 < k := by omega
  filter_upwards [principalAssembly scale₀ hk d, principalNumerics scale₀ hk (show 0 ≤ z-1 by linarith),
    jointCards scale₀ hk' k hz, jointBudget scale₀ hk',hd.eventually (eventually_ge_atTop 1),
    ((U_top hk').comp scale₀.m_top).eventually (eventually_ge_atTop (k*(k*(3*2^k))))]
    with i asm nums cards budgets hD hlen test est
  unfold WeightedExpandedGrid
  intro m N s H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
    full idx e key v H₀ rest b f A D₁ hda hA U V huv hvu _ _ σ₀ r B δ hB hδ
    Ξ Z encode Wexp budget ha hd hW hH hn hdim hwidth den hne size hs hden hall hsize hlog hε
    e₀ C R q P heq hm hi hr hP hsplit hWexp hbud scale radius sz Vars _ _ d₁ hfield hcard fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    Ω single expand hexpand den₀ hne₀ hdenCost hzden hzall reps hsep hweight replacement grid hinj hdegree degree point hZ he sampleSize S tensor node
  let x := gridY m
  obtain ⟨digits,hlen₀,hmem,_,_,hrZ,hrd,hbits,hwave,J',_,hj,u,coeff,corr,out,input,
    hneσ,_,hR,dw,dc,do',di,_,hv,hc',ho,hi',_,approx,G,hG,hg,hclear,hall'⟩ :=
    asm W full idx e key v H₀ rest b f A D₁ hda hA U V huv hvu σ₀ imag himag r B δ hB hδ
      Z encode ha hd hW hH hn hdim hwidth den hne hs hden hall hsize hlog hε heq hm hi hr hP hsplit
  obtain ⟨hheight,hendpoint,hcorr,hcoeff⟩ := nums hwidth hWexp hbud hj hg hrd hbits
  rw [sub_add_cancel] at hheight hendpoint hcorr hcoeff
  have hword : ∀ t u a, a ∈ digits t u →
      (expand t a).length ≤ k ∧ Z a = ((expand t a).map single).prod := by
    intro t u a ha
    obtain ⟨l,hl,rfl⟩ := hmem t u a ha
    exact hexpand t l hl
  let words := fun t j => (digits t (u t j)).flatMap (expand t)
  have hflat := (expandDigits Z single digits expand hlen₀ hword u).1
  have eqops := expandDigitsSum Z single digits expand hword u (waveIndices x) coeff corr
  rw [eqops] at approx
  let ops := (fun t => ∑ j ∈ waveIndices x, coeff t j • ((words t j).map single).prod) + corr

  have hU : 1 ≤ auxU k m := (show 1 ≤ n*s+1 by omega).trans hwidth
  have hbits' := principalBits hU hheight
  have hradius : 1 ≤ radius := Real.one_le_rpow (by norm_num) (sq_nonneg _)
  obtain ⟨hscale,hnext⟩ := principalBitsScale m z hD (show 0 ≤ exponent d k by unfold exponent; positivity) hradius
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hscale
  obtain ⟨_,hx,hw⟩ := cards hdim
  have bound := budgets hlen (Nat.le_of_succ_le hwidth) (Nat.cast_nonneg m)
    (le_refl ((m:ℝ)*radius^z))
  have bound' := budgets hlen (Nat.le_of_succ_le hwidth)
    (show 0 ≤ scale by unfold scale; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hD) _))
    (le_refl (scale*radius^z))

  have joint₀ := jointLetters single (waveIndices x) coeff words corr out input _ _ den₀ hne₀ hdenCost
    hbits' hx hw hzden dw dc do' di hzall (fun t j τ => (hv t j τ).trans hcoeff)
    (fun t τ a b => (hc' t τ a b).trans hcorr) (fun τ a b => (ho τ a b).trans hendpoint)
    (fun τ a b => (hi' τ a b).trans hendpoint) bound
  obtain ⟨hpo,hpi,hpw,hpc⟩ := principalPadic p places Kv embed hover hnorm hint hunit
    (waveIndices x) coeff corr out input dw dc do' di hU (hheight.trans hnext)
  let samples := sliceMatrix ops word out input
  let X₁ := fun τ : K →ₐ[ℚ] ℂ => (WithLp.toLp 2 (fun a => τ (readMatrix samples a)) :
    EuclideanSpace ℂ (ReadIndex H n N s))
  let id₁ : EuclideanSpace ℂ (ReadIndex H n N s) := WithLp.toLp 2 (fun a => stationIdentity a.1 a.2)
  refine est K Vars d₁ n H N s hfield hcard fw places hnePlaces hs₁ Kv embed hdense prime hprime
    compat hn0 hover hnorm hint hunit w hw₀ hweight₀ I Ω single (waveIndices x) coeff words corr
    (fun t j _ => hflat t j) out input joint₀ σ₀ hneσ X₁ (fun _ _ _ => rfl) id₁ (fun _ _ => rfl)
    (approx _ _ (fun _ _ => rfl) (fun _ _ => rfl)) reps hsep hweight replacement grid hinj hdegree degree point
    hpo hpi hpw hpc hZ he ?_ (waveCard m)
    (fun t φ => (Nat.cast_le.mpr (hR t φ.toRingHom)).trans (initialGridRank hrZ))
    (fun t j _ φ => (hv t j φ.toRingHom).trans (hcoeff.trans hp))
    (fun t φ a b => (hc' t φ.toRingHom a b).trans (hcorr.trans hp))
    (fun φ a b => (ho φ.toRingHom a b).trans (hendpoint.trans hp))
    (fun φ a b => (hi' φ.toRingHom a b).trans (hendpoint.trans hp)) S tensor ?_
  · intro v hmem j
    obtain ⟨D',hne',hcost,dl,bl⟩ := sampleSize v hmem j
    exact jointLetters _ _ _ _ _ _ _ _ _ D' hne' hcost (hbits'.trans hscale) (hx.trans hp) (hw.trans hp)
      dl dw dc do' di bl (fun t j τ => (hv t j τ).trans (hcoeff.trans hp))
      (fun t τ a b => (hc' t τ a b).trans (hcorr.trans hp)) (fun τ a b => (ho τ a b).trans (hendpoint.trans hp))
      (fun τ a b => (hi' τ a b).trans (hendpoint.trans hp)) bound'
  · intro v hmem j φ hφ
    obtain ⟨g,U',model,near⟩ := node v hmem j φ hφ
    obtain ⟨_,_,_,_,bl⟩ := sampleSize v hmem j
    exact ⟨g,U',model,bl φ,near⟩

theorem weightedExpandedGridComparison (B : Type) [Field B] [NumberField B]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (z ηWeight : ℝ) (hz : 41 ≤ z) (hηWeight : 0 ≤ ηWeight)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (η₀ E₀ c K₀ C₀ : ℝ),
    0 < η₀ → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (vcount : ℕ) (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    WeightedExpandedGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    WeightedExpandedGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  obtain ⟨accuracy,hpos,run⟩ := weightedGridComparison B hm hd hr hl hk hdim p e
    (z+1) (z+1) ηWeight (by linarith) hηWeight targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  obtain ⟨t,ht,run'⟩ := run (k*(k*(3*2^k))) power η₀ E₀ z c K₀ C₀ _
    hη₀ hz hE₀ hc hzc hC₀ (initialGrid hm k) vcount b₀ cGrid hbc
  refine ⟨t,ht,?_⟩
  intro b hb hlog
  have bridge (η : ℝ) := weightedExpandedGridByTest imag himag hm hd hr hl hk hdim
    (p := p) (e₁ := e) (power := power) (E₀ := E₀) (K₀ := K₀) (C₀ := C₀)
    (ηWeight := ηWeight) (accuracy := accuracy) (η := η) hz (vcount := vcount) (b₀ := b₀) (cGrid := cGrid)
  filter_upwards [run' hb hlog, bridge η₀, bridge (1/2)] with j ex use₁ use₂
  exact ⟨use₁ _ ex.1, use₂ _ ex.2⟩

#print axioms weightedExpandedGridComparison
end Q484.CompareFull



