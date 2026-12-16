import Q484.OnePlaceFull.FixedOperator
import Q484.CompareFull.Four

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


noncomputable def sampleDirection {V : Type} [Fintype V] {B : Type} [Field B] [Algebra B ℂ]
    {k d : ℕ} (H : (Fin k → Fin d) → MvPolynomial V B) (x : V → ℤ)
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ) : (Fin k → Fin d) → ℂ :=
  globalFullTransform U (fun r => algebraMap B ℂ (MvPolynomial.eval (fun j => (x j : B)) (H r)))

def gridExcluded (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E A exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (j : ℕ) (test : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)) → ((Fin k → Fin d) → ℂ) → Prop) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*α)
    let radius := smoothR (M j)
    ∀ (F V : Type) [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F] [Fintype V] [DecidableEq V] (size d₁ : ℕ) (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hL : (Fintype.card (V → Fin size):ℝ) ≤ (2:ℝ)^(A*u))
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
    (ops : Fin (m*ℓ) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F),
    let original := Matrix.of fun r s => readMatrix (sliceMatrix ops word out input) (r,s)
    ∀

    (originalJoint : JointOperators ops out input ((M j:ℝ) * radius^C))
    (σ₀ : F →ₐ[ℚ] ℂ)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (shift : Ideal (𝓞 F) → Fin (m*ℓ) × Bool → Matrix X X (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hsize : t*((m*ℓ+2)*d₁) < size)
    (degree : ∀ v ∈ places, ∀ a i j, (shift v a i j).totalDegree ≤ d₁)
    (x : ∀ v, V → K v) (H B₁ δ : ↥places → ℝ)
    (hH₁ : ∀ v, 1 ≤ H v) (hB : ∀ v, 1 ≤ B₁ v) (hd : ∀ v, 0 ≤ δ v) (hd₁ : ∀ v, δ v ≤ 1)
    (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ H v) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ H v)
    (hm : ∀ v a i j, ‖embed v (ops a i j)‖ ≤ B₁ v)
    (heval : ∀ v a i j, ‖embed v (ops a i j) -
      MvPolynomial.eval (x v) (MvPolynomial.map (embed v) (shift v.val a i j))‖ ≤ δ v)
    (hbudget : ∀ v, H v * (δ v * B₁ v ^ (m*ℓ) * H v) *
      (H v * (B₁ v ^ (m*ℓ) * H v)) ^ t ≤ (2:ℝ)^(-scale)),
    let poly := fun v => sliceMatrix (shift v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    let samples := fun v (i : V → Fin size) =>
      (poly v).map (MvPolynomial.eval (fun a => (grid v a (i a) : F)))
    ∀
    (sampleJoint : ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun a => (shift v a).map
        (MvPolynomial.eval (fun b => (grid v b (i b) : F)))) out input (scale * radius^E))
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M j^k)))
    (tensor : (Fin k → Fin d) → MvPolynomial V B)
    (node : ∀ v ∈ places, ∀ i (φ : F →ₐ[B] ℂ),
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M j^k)))ˣ)
        (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
        let y := sampleDirection tensor (fun a => grid v a (i a)) U
        PhysicalAt k d len (M j) (D j) E₀ z (initial j) (some exponent) power K₀ C₀
          (relabelGroup g S) y ((samples v i).map (φ.restrictScalars ℚ)) ∧
        test (relabelGroup g S) y), False

theorem gridByTest {B : Type} [Field B] [NumberField B] [Algebra B ℂ]
    {M : ℕ → ℕ} {D : ℕ → ℝ} {k d p e len power j : ℕ}
    {C E A accuracy η₀ E₀ z K₀ C₀ : ℝ} {initial : ℕ → ℝ}
    {test : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)) → ((Fin k → Fin d) → ℂ) → Prop}
    (exclude : fixedOperatorExcluded B M D k (exponent d k) p e C E A accuracy d len power η₀ E₀ z K₀ C₀ initial j)
    (enough : ∀ S y, test S y → Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*
      smoothR (M j)^(max (E₀+3) accuracy + 2 + 1)))) y) :
    gridExcluded B M D k (exponent d k) p e C E A accuracy d len power η₀ E₀ z K₀ C₀ initial j test := by
  unfold gridExcluded
  intro U u t scale radius F V _ _ _ _ _ _ size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ ops out input original originalJoint σ₀ X₀ hx₀
    Z₀ hz₀ approx shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval
    hbudget poly samples sampleJoint S tensor node
  refine exclude F V size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X ops out input originalJoint σ₀ X₀ hx₀ Z₀ hz₀ approx shift grid hinj hsize degree
    x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval hbudget sampleJoint ?_
  intro v hv i φ
  obtain ⟨g,U',model,hclose⟩ := node v hv i φ
  obtain ⟨W,hw,hnear⟩ := enough _ _ hclose
  exact model.single W hw hnear

theorem gridComparison (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A : ℝ) (hE : 0 ≤ E)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (len power : ℕ) (η₀ E₀ z c K₀ C₀ : ℝ) (initial : ℕ → ℝ),
    0 < η₀ → 41 ≤ z → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    (∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) →
    ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    gridExcluded B M D k (exponent d k) p e C E A accuracy d len power η₀ E₀ z K₀ C₀ initial j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    gridExcluded B M D k (exponent d k) p e C E A accuracy d len power (1/2) E₀ z K₀ C₀ initial j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  obtain ⟨accuracy,hpos,run⟩ := fixedOperatorComparison B imag himag hm hd hr hl hk hdim p e C E A
    hE targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit
  let t := max (E₀ + 3) accuracy + 2 + 1
  refine ⟨t,by unfold t; linarith only [hpos,le_max_right (E₀+3) accuracy],?_⟩
  intro b hb hlog
  filter_upwards [run len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit,
    run len power (1/2) E₀ z c K₀ C₀ initial (by norm_num) hz hE₀ hc hzc hC₀ hinit,
    fourBoth hm hd hr hl hk hdim hb hlog t] with j ex ex' four
  exact ⟨gridByTest ex (fun _ _ h => h), gridByTest ex' (fun S y h => (four S y h).2)⟩

#print axioms gridComparison
end Q484.CompareFull
