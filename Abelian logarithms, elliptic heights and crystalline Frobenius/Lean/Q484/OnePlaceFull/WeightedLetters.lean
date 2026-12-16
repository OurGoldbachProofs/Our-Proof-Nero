import Q484.OnePlaceFull.WeightedStation
import Q484.OnePlaceFull.Letters
import Q484.OnePlaceFull.LetterBudget
namespace Q484.OnePlaceFull
open Q484.TraceNext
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

def weightedLettersExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E η exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (vcount : ℕ) (b cGrid : ℝ) (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let scale := (M j:ℝ) * (D j:ℝ) ^ (2*α)
    let radius := smoothR (M j)
    let size := ⌊scale*radius^cGrid⌋₊+1
    ∀ (F V : Type) [Field F] [NumberField F] [Fintype V] [DecidableEq V] (d₁ : ℕ) (m n N ℓ : ℕ)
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
    (node : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      SinglePresented k d len (M j) (D j) η₀ E₀ z (initial j)
        (some exponent) power K₀ C₀ ((samples v i).map σ)), False

theorem weightedLettersComparison {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    ∀ (vcount : ℕ) (b cGrid : ℝ), b+2 ≤ cGrid → ∀ᶠ j in atTop,
    weightedLettersExcluded M D k (exponent d k) p e C E η accuracy d len power η₀ E₀ z K₀ C₀ initial vcount b cGrid j := by
  obtain ⟨accuracy,hpos,run⟩ := weightedStationComparison hm hd hr hl hk hdim p e C E 1 η
    hE hη targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit
  intro vcount b cGrid hbc
  have ha : 0 < exponent d k := by unfold exponent; positivity
  filter_upwards [singlePresentationSize hm hd hr hl hk hdim,
    letterBudget hm hd hr hl (show 0 < k by omega) ha b cGrid hbc vcount len,
    run len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit]
    with j dims budget exclude
  unfold weightedLettersExcluded
  intro U u scale radius size F V _ _ _ _ d₁ m n N ℓ hfield hcard fw places hnePlaces
    hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ Ξ letters indices coeff digits corr hlen out input ops original
    originalJoint σ₀ hne X₀ hx₀ Z₀ hz₀ approx reps hsep hweight replacement grid hinj hdegree degree x H δ shift
    ho hi hw hc hZ he poly samples sampleJoint node
  obtain ⟨v,hv⟩ := hnePlaces
  have : NeZero size := ⟨(Nat.succ_ne_zero _)⟩
  let i : V → Fin size := fun _ => 0
  have hdeg : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hpos' := (mul_pos (Real.rpow_pos_of_pos (smoothR_pos (M j)) (-η)) hdeg).trans_le
    (hweight v hv i)
  obtain ⟨σ,hσ⟩ := Finset.card_pos.mp (show 0 < (reps v i).card from
    Nat.cast_pos.mp (pos_of_mul_pos_right hpos' (by norm_num)))
  obtain ⟨hdim',hw'⟩ := dims (node v hv i σ hσ)
  have hn : m*ℓ ≤ U := by
    have hn₀ := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      (show 1 ≤ (Fintype.card (sliceData n m N ℓ) : ℝ) by exact_mod_cast hdim')
    have hh : ((m*ℓ:ℕ):ℝ) ≤ (auxU k (M j):ℝ) := by
      linarith only [hw',hn₀,Nat.cast_nonneg (α := ℝ) (auxU k (M j))]
    exact_mod_cast hh
  have hp : 0 ≤ scale := budget.2.1
  have hR : 0 < radius := smoothR_pos _
  have hH : 1 ≤ H := Real.one_le_rpow (by norm_num) (by positivity)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have build (w : ↥places) := stationFromLetters (embed w) (x w) letters (replacement w.val)
    indices coeff digits corr out input (fun i : V → Fin size => fun a => (grid w.val a (i a) : F))
    len H δ hH hδ hδ' hlen (hw w) (hc w) (hZ w) (he w) (degree w.val w.property)
    originalJoint (sampleJoint w.val w.property)
  exact exclude F V size (len*d₁) m n N ℓ hfield (budget.2.2.2 V hcard) fw places ⟨v,hv⟩
    hs K embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X ops out input (build ⟨v,hv⟩).1 σ₀ hne X₀ hx₀ Z₀ hz₀ approx reps hsep hweight
    shift grid hinj (budget.2.2.1 m ℓ d₁ hn hdegree) (fun v hv => (build ⟨v,hv⟩).2.2.1)
    x len budget.1 ho hi (fun w => (build w).2.2.2.1) (fun w => (build w).2.2.2.2)
    (fun v hv => (build ⟨v,hv⟩).2.1) node

#print axioms weightedLettersComparison
end Q484.OnePlaceFull

