import Q484.ThetaPlace.Arithtrace
import Q484.ExtensionsFull.VariableShape
import Q484.TraceFull.Reindex

namespace Q484.ThetaPlace
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

/-- Exclusion of the first alternative at the specified level. -/
def chosenComplexExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α θ : ℝ)
    (e : ℕ) (C : ℝ) (power : ℕ) (slack fraction gain : ℕ → ℝ) (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let scale := (M j:ℝ) * D j ^ ((1+θ)*α)
    let radius := smoothR (M j)
    let cap := (2:ℝ)^(M j ^ power)
    ∀ (F : Type) [Field F] [NumberField F] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (samples : SliceArray n m N ℓ F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (readMatrix samples (i,j))) (H : ℝ)
    (height : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix samples (i,j))‖) ≤ H)
    (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hx : ∀ σ i j, X σ (i,j) = σ (readMatrix samples (i,j)))
    (Z : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (hz : ∀ i j, Z (i,j) = stationIdentity i j)
    (approx : ‖X σ₀ - Z‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z‖)
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ σ, σ ∈ reps → conjEmbedding σ ∉ reps)
    (hbad : ¬represented reps σ₀)
    (w : ℝ) (hw : w * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ))
    (hOrig : H ≤ (M j:ℝ) * radius^C) (hw₀ : (D j)^(-α) ≤ w)
    (model : ∀ σ ∈ reps, ∃ H I A ρ : ℕ, (0 < A ∧ 0 < I ∧ 0 < H ∧
        logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
        gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
        (ρ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j) ∧
      RawModel (Fin H) (Fin I) n m N ℓ A ρ cap ((2:ℝ)^(-scale)) (samples.map σ)), False

/-- Exclusion of the second alternative, allowing the smaller complex
sets of Section 3.5 separately for each sample. -/
def chosenFiniteExcluded (M : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) (α θ : ℝ) (p : ℕ)
    (e : ℕ) (C E A η exponent : ℝ) (power : ℕ) (slack fraction gain : ℕ → ℝ)
    (j : ℕ) : Prop :=
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := (M j:ℝ) * D j ^ ((1+θ)*α)
    let radius := smoothR (M j)
    let cap := (2:ℝ)^(M j ^ power)
    let err := (2:ℝ)^(-(scale * radius^exponent))
    ∀ (F L : Type) [Field F] [NumberField F] [Fintype L] (m n N ℓ : ℕ)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (M j:ℝ)^e)
    (hL : (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*u))
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (fw : Q484.Local.complexBallApproximation F)
    (places : Finset (Ideal (𝓞 F)))
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (originPower : ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v j, ‖embed v (originPower j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
      (2 : ℝ) ^ (-scale))
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) F) (hA : ∀ j, originPower j = ∏ k, original (j.1 k) (j.2 k))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (hOrig : n₀ ≤ (M j:ℝ) * radius^C)
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (samples : Ideal (𝓞 F) → L → SliceArray n m N ℓ F)
    (sampleHeight : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (readMatrix (samples v.val i) (r,s)))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (readMatrix (samples v.val i) (r,s))‖) ≤ sampleHeight)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, readMatrix (samples v.val i) (r k,s k))
    (hSample : sampleHeight ≤ scale * radius^E)
    (model : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → ∃ H I A ρ : ℕ, (0 < A ∧ 0 < I ∧ 0 < H ∧
        logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
        gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
        (ρ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j) ∧
      RawModel (Fin H) (Fin I) n m N ℓ A ρ cap err ((samples v i).map σ)), False

/-- The two alternatives are impossible beyond a common level. The
required sample accuracy is fixed before choosing the model size
and the uniform bounds on dimensions and ranks. -/
theorem arithtrace_selected {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ (power : ℕ) (slack fraction gain : ℕ → ℝ),
    slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201) →
    fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹) →
    Tendsto gain atTop atTop → ∀ᶠ j in atTop,
    chosenComplexExcluded M D k α θ e C power slack fraction gain j ∧
    chosenFiniteExcluded M D k α θ p e C E A η exponent power slack fraction gain j := by
  obtain ⟨exponent,hpos,hboth⟩ := arithtrace hm hd hr hl hk ha ha1 ht ht1 p e C E A η
    hE hη targets data ext flux seed
  refine ⟨exponent,hpos,?_⟩
  intro power slack fraction gain hslack hfraction hgain
  filter_upwards [hboth power slack fraction gain hslack hfraction hgain,
    hd.eventually (eventually_gt_atTop 0)] with j hj hdj
  constructor
  · unfold chosenComplexExcluded
    intro U u scale radius cap F _ _ m n N ℓ hfield hdim0 hwidth fw samples G hG
      clear H height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw hOrig hw₀ model
    have hw' : 0 < w := (Real.rpow_pos_of_pos hdj (-α)).trans_le hw₀
    obtain ⟨core,rep,copies,rank,hdims,shape,models⟩ := variableShape
      (cap := cap) (err := (2:ℝ)^(-scale)) ({()} : Finset Unit)
      (fun _ (_ : Unit) => samples) (fun _ _ => reps)
      (fun _ _ _ => hsep) hw' (fun _ _ _ => hw) (fun H I A ρ =>
        0 < A ∧ 0 < I ∧ 0 < H ∧
        logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
        gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
        (ρ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j) (fun _ _ _ => model)
    exact hj.1 F m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height hH
      σ₀ hne X hx Z hz approx reps hsep hbad w hw hOrig hw₀
      (core () ()) (rep () ()) (copies () ()) (rank () ())
      (hdims () (by simp) ()) (shape () (by simp) ()) (models () (by simp) ())
  · unfold chosenFiniteExcluded
    intro U u t scale radius cap err F L _ _ _ m n N ℓ hfield hL hdim0 hwidth fw places
      hs K _ embed hdense ultra prime hprime compat originPower T coeff hfit hn0 hover hnorm hint
      hunit w hw₀ hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀
      Z₀ hz₀ approx reps hsep hweight samples sampleHeight den hneD clear height hH ht hSample model
    obtain ⟨core,rep,copies,rank,hdims,shape,models⟩ := variableShape places samples reps hsep
      (Real.rpow_pos_of_pos (smoothR_pos (M j)) (-η)) hweight (fun H I A ρ =>
        0 < A ∧ 0 < I ∧ 0 < H ∧
        logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
        gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
        (ρ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j) model
    exact hj.2 F L m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense ultra
      prime hprime compat originPower T coeff hfit hn0 hover hnorm hint hunit w hw₀ hweight₀
      original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx
      reps hsep hweight samples sampleHeight den hneD clear height hH ht hSample
      core rep copies rank hdims shape models

#print axioms arithtrace_selected
end Q484.ThetaPlace

