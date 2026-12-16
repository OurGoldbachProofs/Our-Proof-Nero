import Q484.MixedFull.Expanded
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


open Q484.Mixed Q484.OneEquation Q484.Main
open scoped Matrix
def MixedNodeGrid (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ accuracy : ℝ)
    (vcount : ℕ) (b₀ cGrid : ℝ) (i₀ : ℕ)
    (t : ℝ) (deg : ℕ) : Prop :=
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
    (tensor : (Fin k → Fin d) → MvPolynomial Vars ℚ)
    (ιe : Fin d ≃ Letter Vars) (τ : ℂ) (P₀ : Matrix Vars Vars ℂ)
    (ex : ℕ) (test : GridTest k (jetFin ιe) (algebraMap ℚ ℂ)
      ((periodDiagonal τ P₀).submatrix ιe ιe) tensor m deg ex t S)
    (bound : ∀ v ∈ places, ∀ a j, (grid v a j).natAbs ≤ m^ex)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      ∃ g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ,
        let x := fun a => grid v a (i a)
        let U := fun _ : Fin k => (((periodDiagonal τ P₀).submatrix ιe ιe) *
          (jetFin ιe).map (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun a => (x a : ℂ))))ᵀ
        let y := sampleDirection tensor x U
        let Z₁ := fun a => (replacement v a).map
          (MvPolynomial.eval (fun b => (grid v b (i b) : K)))
        LocalizedLetters (D i₀) E₀ (some accuracy) power K₀ C₀ S g y
          (φ.restrictScalars ℚ).toRingHom I Z₁ H n N s), False

theorem mixedGridComparison (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {deg : ℕ → ℕ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto (fun i => (deg i : ℝ)) atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (deg i : ℝ)))
    (hl : (fun i => Real.log (deg i : ℝ)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (E₀ c K₀ C₀ : ℝ),
    2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (vcount : ℕ) (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ᶠ j in atTop,
    MixedNodeGrid B imag M (fun i => (deg i : ℝ)) k d p e power E₀ z K₀ C₀ accuracy vcount b₀ cGrid j t (deg j) := by
  obtain ⟨accuracy,hpos,run⟩ := expandedGridComparison B imag himag hm hd hr hl hk hdim p e z hz
    targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro power E₀ c K₀ C₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  obtain ⟨t,ht,run'⟩ := run power (1/2) E₀ c K₀ C₀ (by norm_num) hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  refine ⟨t,ht,?_⟩
  have ready := run' (b := fun _ => 1) (Eventually.of_forall fun _ => le_rfl)
    (by
      refine isLittleO_iff.mpr fun ε hε => Eventually.of_forall fun i => ?_
      simp only [Real.log_one, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg _))
  filter_upwards [ready] with j hj
  exact mixed_expanded_grid B imag M (fun i => (deg i : ℝ)) k d p e power E₀ z K₀ C₀
    accuracy vcount b₀ cGrid j t (deg j) rfl hj.1

end Q484.CompareFull
