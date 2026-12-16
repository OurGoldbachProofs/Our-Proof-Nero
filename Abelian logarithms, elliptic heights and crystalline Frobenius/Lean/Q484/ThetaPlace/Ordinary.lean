import Q484.ThetaPlace.Paper
import Q484.TraceFull.FloorScale
import Q484.ThetaPlace.FloorPrecision
import Q484.Perimeter.FlatLaw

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

theorem ordinaryObstruction {M : ℕ → ℕ} {D : ℕ → ℝ}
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
    (htensor : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, readMatrix (samples v.val i) (r k,s k))
    (hSample : sampleHeight ≤ scale * radius^E)
    (core rep copies rank : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → ℕ)
    (hdims : ∀ v ∈ places, ∀ i σ, represented (reps v i) σ →
      core v i (conjEmbedding σ) = core v i σ ∧ rep v i (conjEmbedding σ) = rep v i σ ∧
      copies v i (conjEmbedding σ) = copies v i σ ∧ rank v i (conjEmbedding σ) = rank v i σ)
    (shape : ∀ v ∈ places, ∀ i σ,
      let A := copies v i σ
      let I := rep v i σ
      let H := core v i σ
      0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
      gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
      (rank v i σ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j)
    (model : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RawModel (Fin (core v i σ)) (Fin (rep v i σ)) n m N ℓ (copies v i σ)
        (rank v i σ) cap err ((samples v i).map σ)), False := by
  have h := floor_scale hm hd hr hl
  obtain ⟨exponent,hpos,hstop⟩ := Q484.ThetaPlace.paperObstruction h hk ha ht ht1 p e C (E+1) A η (by linarith) hη
    (ordinary_planar_input targets data ext flux seed)
  refine ⟨exponent,hpos,?_⟩
  intro power slack fraction gain hslack hfraction hgain
  filter_upwards [hstop power, hslack.def zero_lt_one, hfraction.def zero_lt_one,
    hgain.eventually (eventually_ge_atTop 607),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 2), floor_compare hd,
    (smooth_top.comp hm).eventually (eventually_ge_atTop 8)] with j stop hsl hfr hg hu hc hR
  intro U u t scale radius cap err F L _ _ _ m n N ℓ hfield hL hdim0 hwidth fw places
    hs K _ embed hdense ultra prime hprime compat originPower T coeff hfit hn0 hover hnorm hint
    hunit w hw₀ hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀
    Z₀ hz₀ approx reps hsep hweight samples sampleHeight den hneD clear height hH htensor hSample
    core rep copies rank hdims shape model
  obtain ⟨hwt,hprec,hsamp⟩ := Q484.ThetaPlace.floorPrecision (M j) E hc.1 hc.2.1 hc.2.2 ha ha1 ht ht1 hR
  have hscale : Q484.Scales.precision ((1+θ)*α/2) (M j) ⌊D j⌋₊ ≤ scale := hprec
  refine stop F L m n N ℓ hfield hL hdim0 hwidth fw places hs K embed hdense ultra
    prime hprime compat originPower T coeff ?_ hn0 hover hnorm hint hunit w (hwt.trans hw₀) hweight₀
    original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀ Z₀ hz₀ approx
    reps hsep hweight samples sampleHeight den hneD clear height hH htensor (hSample.trans hsamp) core rep copies rank
    hdims ?_ ?_
  · intro v i
    exact (hfit v i).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hscale))
  swap
  ·
    intro v hv i σ hσ
    obtain ⟨b,c,r,l,y,hb,hc₁,hc₂,hr₁,hl₁,he,hy⟩ := model v hv i σ hσ
    refine ⟨b,c,r,l,y,hb,hc₁,hc₂,hr₁,hl₁,?_,hy⟩
    intro a b
    exact (he a b).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg (smoothR_pos _).le _))))
  change 2 ≤ U at hu
  have hl : 1 ≤ logb 2 U := by
    rw [logb, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact log_le_log (by norm_num) (by exact_mod_cast hu)
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ 1 / (auxU k (M j) : ℝ)^201 by positivity),
    abs_of_nonneg (show 0 ≤ ((auxU k (M j) : ℝ)^500)⁻¹ by positivity)] at hsl hfr
  intro v hv i σ
  obtain ⟨ha₀,hi,hh,hvol,hgap,hrank⟩ := shape v hv i σ
  have gap := (le_div_iff₀ (zero_lt_one.trans_le hl)).mp (hg.trans hgap)
  exact ⟨ha₀,hi,hh,hvol.trans (add_le_add le_rfl ((le_abs_self _).trans hsl)),
    le_trans (by linarith only [hl] : 7 + 600 * logb 2 U ≤ 607 * logb 2 U) gap,
    hrank.trans ((le_abs_self _).trans hfr)⟩

#print axioms Q484.ThetaPlace.ordinaryObstruction
end Q484.ThetaPlace
