import Q484.CompareFull.Grid
import Q484.OnePlaceFull.WeightedLetters
import Q484.CompareFull.Localized
import Q484.CompareFull.NodeRead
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


noncomputable def weightedSampleDirection {V : Type} [Fintype V]
    {B F : Type} [Field B] [Field F] [NumberField F] [Algebra B F] (φ : F →ₐ[ℚ] ℂ)
    {k d : ℕ} (H : (Fin k → Fin d) → MvPolynomial V B) (x : V → ℤ)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ) : (Fin k → Fin d) → ℂ :=
  globalFullTransform U (fun r =>
    φ (algebraMap B F (MvPolynomial.eval (fun j => (x j : B)) (H r))))

def weightedGridExcluded (B : Type) [Field B] [NumberField B] (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E η exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (vcount : ℕ) (b cGrid : ℝ) (j : ℕ) (test : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)) → ((Fin k → Fin d) → ℂ) → Prop) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*α)
    let radius := smoothR (M j)
    let size := ⌊scale*radius^cGrid⌋₊+1
    ∀ (F V : Type) [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F] [Fintype V] [DecidableEq V] (d₁ : ℕ) (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hcard : Fintype.card V = vcount)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (K v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (X : Type) [Fintype X] [DecidableEq X]
    (Ξ : Type) (letters : Ξ → Matrix X X F)
    (indices : Finset ℕ) (coeff : Fin (m*ℓ) × Bool → ℕ → F)
    (digits : Fin (m*ℓ) × Bool → ℕ → List Ξ) (corr : Fin (m*ℓ) × Bool → Matrix X X F)
    (hlen : ∀ t j, j ∈ indices → (digits t j).length ≤ len)
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F),
    let ops := (fun t => ∑ j ∈ indices, coeff t j • ((digits t j).map letters).prod) + corr
    let original := Matrix.of fun r s => readMatrix (sliceMatrix ops word out input) (r,s)
    ∀

    (originalJoint : JointLetters letters indices coeff digits corr out input len ((M j:ℝ) * radius^C))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (reps : Ideal (𝓞 F) → (V → Fin size) → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (replacement : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hdegree : (d₁:ℝ) ≤ scale * radius^b)
    (degree : ∀ v ∈ places, ∀ a i j, (replacement v a i j).totalDegree ≤ d₁)
    (x : ∀ v, V → K v),
    let H := (2:ℝ)^((M j:ℝ)*radius^C)
    let δ := (2:ℝ)^(-30*scale)
    let shift := fun v => stationPoly indices coeff digits corr (replacement v)
    ∀ (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ H) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ H)
    (hw : ∀ v t r, r ∈ indices → ‖embed v (coeff t r)‖ ≤ H)
    (hc : ∀ v t i j, ‖embed v (corr t i j)‖ ≤ H)
    (hZ : ∀ v l i j, ‖embed v (letters l i j)‖ ≤ H)
    (he : ∀ v l i j, ‖embed v (letters l i j) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v) (replacement v.val l i j))‖ ≤ δ),
    let poly := fun v => sliceMatrix (shift v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    let samples := fun v (i : V → Fin size) =>
      (poly v).map (MvPolynomial.eval (fun a => (grid v a (i a) : F)))
    ∀
    (sampleJoint : ∀ v ∈ places, ∀ i : V → Fin size,
      JointLetters (fun a => (replacement v a).map
        (MvPolynomial.eval (fun b => (grid v b (i b) : F)))) indices coeff digits corr out input len (scale * radius^E))
    (ht : (indices.card : ℝ) ≤ 3 * radius)
    (hr : ∀ t (φ : F →ₐ[ℚ] ℂ), (((corr t).map φ).rank : ℝ) ≤
      initial j * Fintype.card X)
    (hcoef : ∀ t r, r ∈ indices → ∀ φ : F →ₐ[ℚ] ℂ,
      ‖φ (coeff t r)‖ ≤ (2:ℝ)^(scale*radius^z))
    (hcorr : ∀ t (φ : F →ₐ[ℚ] ℂ) a b, ‖φ (corr t a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (hout : ∀ (φ : F →ₐ[ℚ] ℂ) a b, ‖φ (out a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (hin : ∀ (φ : F →ₐ[ℚ] ℂ) a b, ‖φ (input a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M j^k)))
    (tensor : (Fin k → Fin d) → MvPolynomial V B)
    (node : ∀ v ∈ places, ∀ (i : V → Fin size) (φ : F →ₐ[ℚ] ℂ), φ ∈ reps v i →
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M j^k)))ˣ)
        (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
        let y := weightedSampleDirection φ tensor (fun a => grid v a (i a)) U
        let letters₁ := fun a => (replacement v a).map
          (MvPolynomial.eval (fun b => (grid v b (i b) : F)))
        LocalizedLetters (D j) E₀ (some exponent) power K₀ C₀ S g y
          φ.toRingHom X letters₁ n m N ℓ ∧
        (∀ a r s, ‖φ (letters₁ a r s)‖ ≤ (2:ℝ)^(scale*radius^z)) ∧
        test (relabelGroup g S) y), False

theorem weightedGridByTest {B : Type} [Field B] [NumberField B]
    {M : ℕ → ℕ} {D : ℕ → ℝ} {k d p e len power j : ℕ}
    {C E η accuracy η₀ E₀ z K₀ C₀ : ℝ} {initial : ℕ → ℝ}
    {vcount : ℕ} {b cGrid : ℝ}
    {test : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)) → ((Fin k → Fin d) → ℂ) → Prop}
    (exclude : weightedLettersExcluded M D k (exponent d k) p e C E η accuracy d len power η₀ E₀ z K₀ C₀ initial vcount b cGrid j)
    (enough : ∀ S y, test S y → Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*
      smoothR (M j)^(max (E₀+3) accuracy + 2 + 1)))) y) :
    weightedGridExcluded B M D k (exponent d k) p e C E η accuracy d len power η₀ E₀ z K₀ C₀ initial vcount b cGrid j test := by
  unfold weightedGridExcluded
  intro U u scale radius size F V _ _ _ _ _ _ d₁ m n N ℓ hfield hcard fw places hnePlaces
    hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ Ξ letters indices coeff digits corr hlen out input ops original
    originalJoint σ₀ hne X₀ hx₀ Z₀ hz₀ approx reps hsep hweight replacement grid hinj hdegree degree x H δ shift
    ho hi hw hc hZ he poly samples sampleJoint ht hr hcoef hcorr hout hin S tensor node
  refine exclude F V d₁ m n N ℓ hfield hcard fw places hnePlaces
    hs K embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X Ξ letters indices coeff digits corr hlen out input originalJoint σ₀ hne X₀ hx₀ Z₀ hz₀
    approx reps hsep hweight replacement grid hinj hdegree degree x ho hi hw hc hZ he sampleJoint ?_
  intro v hv i φ hφ
  obtain ⟨g,U',localize,hsample,hclose⟩ := node v hv i φ hφ
  obtain ⟨W,hW,hnear⟩ := enough _ _ hclose
  have station := localize.station len z (initial j)
  have model := station indices coeff digits corr out input ht hlen
    (fun t j hj => hcoef t j hj φ) (fun t => hcorr t φ) (hout φ) (hin φ) hsample (fun t => hr t φ)
  have heq : samples v i = _ := nodeRead indices coeff digits corr (replacement v) out input
    (fun a => (grid v a (i a) : F))
  change SinglePresented k d len (M j) (D j) η₀ E₀ z (initial j) (some accuracy)
    power K₀ C₀ ((samples v i).map φ)
  rw [heq]
  exact model.single W hW hnear

theorem weightedGridComparison (B : Type) [Field B] [NumberField B]
    {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (len power : ℕ) (η₀ E₀ z c K₀ C₀ : ℝ) (initial : ℕ → ℝ),
    0 < η₀ → 41 ≤ z → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    (∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) →
    ∀ (vcount : ℕ) (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    weightedGridExcluded B M D k (exponent d k) p e C E η accuracy d len power η₀ E₀ z K₀ C₀ initial vcount b₀ cGrid j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    weightedGridExcluded B M D k (exponent d k) p e C E η accuracy d len power (1/2) E₀ z K₀ C₀ initial vcount b₀ cGrid j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  obtain ⟨accuracy,hpos,run⟩ := weightedLettersComparison hm hd hr hl hk hdim p e C E η
    hE hη targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit vcount b₀ cGrid hbc
  let t := max (E₀ + 3) accuracy + 2 + 1
  refine ⟨t,by unfold t; linarith only [hpos,le_max_right (E₀+3) accuracy],?_⟩
  intro b hb hlog
  filter_upwards [run len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit vcount b₀ cGrid hbc,
    run len power (1/2) E₀ z c K₀ C₀ initial (by norm_num) hz hE₀ hc hzc hC₀ hinit vcount b₀ cGrid hbc,
    fourBoth hm hd hr hl hk hdim hb hlog t] with j ex ex' four
  exact ⟨weightedGridByTest (B := B) ex (fun _ _ h => h), weightedGridByTest (B := B) ex' (fun S y h => (four S y h).2)⟩

#print axioms weightedGridComparison
end Q484.CompareFull

