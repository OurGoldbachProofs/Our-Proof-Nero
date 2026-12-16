import Q484.ThetaPlace.Ordinary
import Q484.TraceComplex.Geometry
import Q484.TraceComplex.Trace
import Q484.ThetaPlace.ComplexBudget
import Q484.TraceComplex.Charge

namespace Q484.ThetaPlace
open Q484.TraceComplex Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

theorem complexObstruction {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (e : ℕ) (C : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary) :
    ∀ (power : ℕ) (slack fraction gain : ℕ → ℝ),
    slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201) →
    fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹) →
    Tendsto gain atTop atTop → ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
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
    (core rep copies rank : (F →ₐ[ℚ] ℂ) → ℕ)
    (hdims : ∀ σ, represented reps σ →
      core (conjEmbedding σ) = core σ ∧ rep (conjEmbedding σ) = rep σ ∧
      copies (conjEmbedding σ) = copies σ ∧ rank (conjEmbedding σ) = rank σ)
    (shape : ∀ σ,
      let A := copies σ
      let I := rep σ
      let H := core σ
      0 < A ∧ 0 < I ∧ 0 < H ∧
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + slack j ∧
      gain j ≤ (((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H) / logb 2 U ∧
      (rank σ:ℝ) / ((A:ℝ)*I*H) ≤ fraction j)
    (model : ∀ σ, σ ∈ reps →
      RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ (copies σ)
        (rank σ) cap ((2 : ℝ)^(-scale)) (samples.map σ)), False := by
  intro power slack fraction gain hslack hfraction hgain
  have h := floor_scale hm hd hr hl
  obtain ⟨bound,hsymbols⟩ := asymSymbols h hk ((1+θ)*α/2) 0 0 power
  filter_upwards [hslack.def zero_lt_one, hfraction.def zero_lt_one,
    hgain.eventually (eventually_ge_atTop 607),floor_compare hd,
    hsymbols, Q484.ThetaPlace.asymComplexBudget h hk ha ht ht1 e C, asymComplexCharge h hk (mul_pos ht ha) C e,
    asymCharge h hk (mul_pos ht ha) C e,asymRound h hk bound,eventuallyATG h hk (mul_pos ht ha),
    ((U_top hk).comp hm).eventually (eventually_ge_atTop 40),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 8),
    hm.eventually (eventually_gt_atTop 0),hm.eventually (Q484.Scales.grid_size hk e)]
    with j hsl hfr hg hc symbols orig extra charge roundBound atg hU hradius hm₀ hgrid
  intro U u scale radius cap F _ _ m n N ℓ hfield hdim0 hwidth fw samples G hG
    clear H height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw hOrig hw₀
    core rep copies rank hdims shape model
  change 40 ≤ U at hU
  let t := U^100
  have hsteps : 0 < m*ℓ := by
    obtain ⟨ha',_,hh',_,gap,_⟩ := shape σ₀
    have hl' : 0 < logb 2 U := div_pos (Real.log_pos
      (by exact_mod_cast (show 1 < U by omega))) (Real.log_pos (by norm_num))
    exact Q484.ThetaPlace.stepsOfGap ha' hh' (lt_of_lt_of_le (mul_pos (by norm_num) hl')
      ((le_div_iff₀ hl').mp (hg.trans gap)))
  change 8 ≤ radius at hradius
  have hm' : 0 < (M j:ℝ) := by exact_mod_cast hm₀
  let P := Q484.Scales.precision ((1+θ)*α/2) (M j) ⌊D j⌋₊
  let q := upperQ (θ*α) (M j) ⌊D j⌋₊
  let d := Fintype.card (sliceData n m N ℓ)
  let Terms := ↥({⊥} : Finset (Ideal (𝓞 F))) × Unit × (F →ₐ[ℚ] ℂ)
  letI : Nonempty Terms := ⟨⟨⟨⊥,by simp⟩,(),σ₀⟩⟩
  obtain ⟨hwt,hprec,_⟩ := Q484.ThetaPlace.floorPrecision (M j) 0 hc.1 hc.2.1 hc.2.2 ha ha1 ht ht1 hradius
  have hP : P ≤ scale := hprec
  have hp : 0 ≤ P := mul_nonneg hm'.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨hbits,hd',hentries⟩ := widthExtras hwidth hdim0 hU
  obtain ⟨hqScale,origBudget⟩ := orig F H w hfield hOrig (hwt.trans hw₀)
  have hcharge := charge (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) H Z hbits hd'
    (fieldExtras hfield) hOrig (by intro i l; rw [hz,stationIdentity]; split <;> simp)
  have hextra := extra (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) H P hbits hd'
    (fieldExtras hfield) hOrig hqScale
  have trace := complexTrace fw q t P radius u ((2:ℝ)^(-(u^390))) hp hradius samples G
    hG clear H height hH σ₀ hne X hx Z hz approx reps hsep hbad w hw origBudget hcharge hextra
  obtain ⟨_,hcoeff,hcoeff',_,hcap⟩ := symbols
  obtain ⟨hB,hcap'⟩ := hcap cap le_rfl
  have h1 : 1 ≤ u := by unfold u; exact_mod_cast (by omega : 1 ≤ U)
  have hU2 : U ≤ U^2 := by nlinarith
  have hterms : Fintype.card Terms ≤ 2^(U^2) := by
    simp only [Terms,Fintype.card_prod,Fintype.card_coe,Finset.card_singleton,
      Fintype.card_unit,one_mul]
    exact (fieldExtras hfield).trans (hgrid.trans (Nat.pow_le_pow_right (by decide) hU2))
  obtain ⟨hprecision,htail⟩ := roundBound (I := Fin (2^U)) (J := Fin (2^U)) (T := Terms)
    (m*ℓ) d t ((2:ℝ)^(-(u^390))) (hbits.trans hU2)
    (hd'.trans (Nat.pow_le_pow_right (by decide) hU2)) le_rfl (stateCard hU) hterms
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (pow_le_pow_right₀ h1 (by decide : 380 ≤ 390))))
  have htime : (t:ℝ) ≤ 2*u^100 := by
    unfold t u
    rw [Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hdeg := asymRoundDegree (by omega : 8 ≤ U) (hbits.trans hU2) (le_refl (U^100))
  refine complexGeometry (t := t) (ordinary_planar_input targets data ext flux seed)
    hU hsteps hdim0 hwidth htime cap (one_le_pow₀ (by norm_num)) hB hcap'
    q P radius u ((2:ℝ)^(-(u^390))) samples reps hsep core rep copies rank hdims ?_ ?_
    trace hcoeff hcoeff' (M j) (u^4) hm' ((2:ℝ)^(-(u^350))) (4*u^102) ?_ hprecision htail
  · have hlog : 1 ≤ logb 2 U := by
      rw [logb, le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
      exact log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ U))
    simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ 1 / (auxU k (M j) : ℝ)^201 by positivity),
      abs_of_nonneg (show 0 ≤ ((auxU k (M j) : ℝ)^500)⁻¹ by positivity)] at hsl hfr
    intro σ
    obtain ⟨ha₀,hi,hh,hvol,hgap,hrank⟩ := shape σ
    have gap := (le_div_iff₀ (zero_lt_one.trans_le hlog)).mp (hg.trans hgap)
    exact ⟨ha₀,hi,hh,hvol.trans (add_le_add le_rfl ((le_abs_self _).trans hsl)),
      le_trans (by linarith only [hlog] : 7 + 600 * logb 2 U ≤ 607 * logb 2 U) gap,
      hrank.trans ((le_abs_self _).trans hfr)⟩
  · intro σ hσ
    obtain ⟨b,c,r,l,y,hb,hc₁,hc₂,hr₁,hl₁,he,hy⟩ := model σ hσ
    refine ⟨b,c,r,l,y,hb,hc₁,hc₂,hr₁,hl₁,?_,hy⟩
    intro a b
    exact (he a b).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hP))
  · intro value diam hv hv' hd₀ hd₁
    exact atg (m*ℓ) d (2^U) _ Terms value diam diam hdim0 hentries le_rfl hdeg hterms
      hv hv' hd₀ hd₁ hd₁

#print axioms Q484.ThetaPlace.complexObstruction
end Q484.ThetaPlace
