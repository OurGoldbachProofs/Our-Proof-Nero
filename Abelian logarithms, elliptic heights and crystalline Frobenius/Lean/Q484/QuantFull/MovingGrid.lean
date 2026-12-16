import Q484.QuantFull.Receiver
import Q484.QuantFull.Letters
import Q484.QuantFull.ThetaLetterGrid
import Q484.QuantFull.Stopped
namespace Q484.QuantTheta
open Q484.CompareFull Q484.OnePlaceFull
open Q484.Main Q484.TraceNext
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


variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u₁ : ℕ} {E₁ : ℝ} {l₀ : ι → K}

def movingGridExcluded (seq : QuantitativeInput r u₁ E₁ l₀) (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α : ℝ) (p : ℕ)
    (e : ℕ) (C E exponent : ℝ) (d len power : ℕ) (η₀ E₀ z K₀ C₀ : ℝ) (initial : ℕ → ℝ)
    (vcount : ℕ) (b cGrid : ℝ) (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let scale := (M j:ℝ) * (D j:ℝ) ^ ((1+seq.θ)*α)
    let radius := smoothR (M j)
    let size := ⌊scale*radius^cGrid⌋₊+1
    ∀ (F V : Type) [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F] [Fintype V] [DecidableEq V] (d₁ : ℕ) (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hcard : Fintype.card V = vcount)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, F →+* Kv v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (Kv v)]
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
    (σ₀ : F →ₐ[ℚ] ℂ)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (replacement : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hdegree : (d₁:ℝ) ≤ scale * radius^b)
    (degree : ∀ v ∈ places, ∀ a i j, (replacement v a i j).totalDegree ≤ d₁)
    (x : ∀ v, V → Kv v),
    let H := (2:ℝ)^((M j:ℝ)*radius^C)
    let shift := fun v => stationPoly indices coeff digits corr (replacement v)
    ∀ (ho : ∀ v i j, ‖embed v (out i j)‖ ≤ H) (hi : ∀ v i j, ‖embed v (input i j)‖ ≤ H)
    (hw : ∀ v t r, r ∈ indices → ‖embed v (coeff t r)‖ ≤ H)
    (hc : ∀ v t i j, ‖embed v (corr t i j)‖ ≤ H)
    (lift : ∀ v, Kv v →+* K) (isom : ∀ v y, ‖lift v y‖ = ‖y‖)
    (T : Type) (s : Finset T) (weights : ↥places → Ξ → X → X → T → K)
    (words : ↥places → Ξ → X → X → T → List (Fin (Fintype.card ι * r) → Letter ι))
    (hweights : ∀ v a i h t, t ∈ s → ‖weights v a i h t‖ ≤ H)
    (hleft : ∀ v a i h, lift v (embed v (letters a i h)) =
      jetLetter s (weights v a i h) (words v a i h) (pureCoordinates _ (jetDirection ι K)))
    (hright : ∀ v a i h, lift v (MvPolynomial.eval (x v)
      (MvPolynomial.map (embed v) (replacement v.val a i h))) =
      jetLetter s (weights v a i h) (words v a i h) (fun w =>
        MvPolynomial.aeval l₀ (jetTensor _ (fun i => (seq.a j i : ℚ)) (jetDirection ι ℚ)
          (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f j)) w))),
    let poly := fun v => sliceMatrix (shift v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    let samples := fun v (i : V → Fin size) =>
      (poly v).map (MvPolynomial.eval (fun a => (grid v a (i a) : F)))
    ∀
    (sampleJoint : ∀ v ∈ places, ∀ i : V → Fin size,
      JointLetters (fun a => (replacement v a).map
        (MvPolynomial.eval (fun b => (grid v b (i b) : F)))) indices coeff digits corr out input len (scale * radius^E))
    (ht : (indices.card : ℝ) ≤ 3 * radius)
    (hr : ∀ t (φ : F →ₐ[B] ℂ), (((corr t).map (φ.restrictScalars ℚ)).rank : ℝ) ≤
      initial j * Fintype.card X)
    (hcoef : ∀ t r, r ∈ indices → ∀ φ : F →ₐ[B] ℂ,
      ‖φ (coeff t r)‖ ≤ (2:ℝ)^(scale*radius^z))
    (hcorr : ∀ t (φ : F →ₐ[B] ℂ) a b, ‖φ (corr t a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (hout : ∀ (φ : F →ₐ[B] ℂ) a b, ‖φ (out a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (hin : ∀ (φ : F →ₐ[B] ℂ) a b, ‖φ (input a b)‖ ≤ (2:ℝ)^(scale*radius^z))
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M j^k)))
    (tensor : (Fin k → Fin d) → MvPolynomial V B)
    (node : ∀ v ∈ places, ∀ (i : V → Fin size) (φ : F →ₐ[B] ℂ),
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M j^k)))ˣ)
        (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
        let y := sampleDirection tensor (fun a => grid v a (i a)) U
        let letters₁ := fun a => (replacement v a).map
          (MvPolynomial.eval (fun b => (grid v b (i b) : F)))
        Q484.QuantTheta.LocalizedLetters seq.θ (D j) E₀ (some exponent) power K₀ C₀ S g y
          (φ.restrictScalars ℚ).toRingHom X letters₁ n m N ℓ ∧
        (∀ a r s, ‖φ (letters₁ a r s)‖ ≤ (2:ℝ)^(scale*radius^z)) ∧
        Q484.QuantTheta.Close seq.θ (relabelGroup g S) (D j) η₀ ((2:ℝ)^(-(scale*radius^(max (E₀+3) exponent + 2 + 1)))) y), False

/-- At the actual moving stopping indices, a common word expansion suffices.
The local accuracy hypotheses of the fixed-place theorem are derived here. -/
theorem movingGridComparison {seq : QuantitativeInput r u₁ E₁ l₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C₁ β L : ℝ} {b₁ : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b₁) (hC : ScaleBound b₁ u₁ C₁)
    (hβ : 0 < β) (hβ' : β < 1) (hl : 0 < L)
    {stage M q : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ}
    (stop : Stopped seq A C₁ τ U v p stage q M)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B) (himag : imag^2 = -1)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (C E : ℝ) (hE : 0 ≤ E)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    let D := fun n => ((⌈stageD β L (seq.powerStage A n (stage n))⌉₊ : ℕ) : ℝ)
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (len power : ℕ) (η₀ E₀ z c K₀ C₀ : ℝ) (initial : ℕ → ℝ),
    0 < η₀ → 41 ≤ z → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    (∀ b : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-b))) →
    ∀ (vcount : ℕ) (b cGrid : ℝ), b+2 ≤ cGrid → ∀ᶠ j in atTop,
    movingGridExcluded seq B M D k (exponent d k) p e C E accuracy d len power η₀ E₀ z K₀ C₀ initial vcount b cGrid j := by
  intro D
  obtain ⟨hp,receive⟩ := hs.receiver hr hA hb hC hβ hβ' hl stop.range
  obtain ⟨accuracy,hpos,run⟩ := Q484.ThetaPlace.fixedLettersComparison seq.ht seq.ht' B imag himag hp.m_top
    (tendsto_natCast_atTop_atTop.comp hp.D_top) hp.log_R hp.log_D hk hdim p e C E
    hE targets data ext flux seed
  refine ⟨accuracy,hpos,?_⟩
  intro len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit vcount b cGrid hbc
  let α := exponent d k
  have ha : 0 < α := by unfold α exponent; positivity
  have ht : 0 < (1+seq.θ)*α := mul_pos (add_pos zero_lt_one seq.ht) ha
  filter_upwards [run len power η₀ E₀ z c K₀ C₀ initial hη₀ hz hE₀ hc hzc hC₀ hinit
    vcount b cGrid hbc, receive ((1+seq.θ)*α+1) (by positivity),
    (hp.R_D C ht).bound (show (0:ℝ) < 1 by norm_num),
    (show Tendsto D atTop atTop from tendsto_natCast_atTop_atTop.comp hp.D_top).eventually
      (eventually_ge_atTop 2)] with j exclude recj hR hD
  have hdj : 0 < D j := by linarith
  have hcost : smoothR (M j) ^ C ≤ D j ^ ((1+seq.θ)*α) := by
    change ‖smoothR (M j) ^ C‖ ≤ 1 * ‖D j ^ ((1+seq.θ)*α)‖ at hR
    simpa only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hdj _),
      abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos _) _)] using hR
  have gridEx := Q484.QuantTheta.letterGridByTest exclude (test := fun S y => Q484.QuantTheta.Close seq.θ S (D j) η₀
    ((2:ℝ)^(-(((M j:ℝ)*D j^((1+seq.θ)*exponent d k))*smoothR (M j)^(max (E₀+3) accuracy + 2 + 1)))) y)
    (fun _ _ h => h)
  unfold movingGridExcluded
  intro U u scale radius size F V _ _ _ _ _ _ d₁ m n N ℓ hfield hcard fw places hnePlaces
    hmax Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ Ξ letters indices coeff digits corr hlen out input ops original
    originalJoint σ₀ X₀ hx₀ Z₀ hz₀ approx replacement grid hinj hdegree degree x H shift
    ho hi hw hc' lift isom T s weights words hweights hleft hright poly samples sampleJoint terms rank coeffs corrBound hOut hIn S tensor node
  let P := (M j:ℝ)*D j^((1+seq.θ)*α+1)
  have hbudget : (M j:ℝ)*radius^C ≤ 30*(P-scale) := by
    have hs₀ : 0 ≤ scale := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hdj.le _)
    have heq : P = scale * D j := by
      unfold P
      rw [Real.rpow_add_one hdj.ne', ← mul_assoc]
      <;> rfl
    have hc₁ : (M j:ℝ)*radius^C ≤ scale :=
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left hD hs₀]
  have pair := fun v a i h => jetLetterPair (H := H) (δ := (2:ℝ)^(-30*P))
    (by positivity) (by unfold H; positivity) recj.2.2 s
    (weights v a i h) (words v a i h) (hweights v a i h)
  refine gridEx F V d₁ m n N ℓ hfield hcard fw places hnePlaces hmax Kv embed hdense
    prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀ X Ξ letters indices coeff
    digits corr hlen out input originalJoint σ₀ X₀ hx₀ Z₀ hz₀ approx replacement grid hinj
    hdegree degree x ho hi hw hc' ?_ ?_ sampleJoint terms rank coeffs corrBound hOut hIn S tensor node
  · intro v a i h
    rw [← isom v, hleft]
    exact (pair v a i h).1
  · intro v a i h
    rw [← isom v, map_sub, hleft, hright]
    refine (pair v a i h).2.2.trans ?_
    unfold H
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change (M j:ℝ)*radius^C + -30*P ≤ -30*scale
    linarith only [hbudget]

#print axioms movingGridComparison
end Q484.QuantTheta





