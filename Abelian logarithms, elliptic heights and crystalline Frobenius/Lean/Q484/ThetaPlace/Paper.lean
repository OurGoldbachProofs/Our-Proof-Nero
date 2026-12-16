import Q484.TraceFull.VariableObstruction
import Q484.ThetaPlace.Original
import Q484.TraceFull.AsymSample
import Q484.TraceFull.AsymTerms
import Q484.TraceFull.AsymCharge
import Q484.TraceFull.AsymRound
import Q484.TraceFull.AsymSymbols
import Q484.TraceFull.AsymExtras
import Q484.TraceFull.AsymError
import Q484.TraceFull.Two
import Q484.TraceFull.Empty
import Q484.TraceFull.RawModel

namespace Q484.ThetaPlace
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

theorem stepsOfGap {s A H : ℕ} (ha : 0 < A) (hh : 0 < H)
    (gap : 0 < (s:ℝ) - logb 2 A - 2 * logb 2 H) : 0 < s := by
  have hn (x : ℕ) (hx : 0 < x) : 0 ≤ logb 2 x :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x from hx)))
      (Real.log_nonneg (by norm_num))
  have : 0 < (s:ℝ) := by linarith [hn A ha,hn H hh]
  exact_mod_cast this

theorem paperObstruction {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (C E A η : ℝ) (hE : 0 ≤ E) (hη : 0 ≤ η)
    {Γ : Type*} (plane : PlanarInput Γ) :
    ∃ exponent : ℝ, 0 < exponent ∧ ∀ power : ℕ, ∀ᶠ j in atTop,
    let U := auxU k (M j)
    let u := (U:ℝ)
    let t := U^100
    let scale := Q484.Scales.precision ((1 + θ) * α / 2) (M j) (D j)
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
    (w : ℝ) (hw₀ : (D j:ℝ)^(-α) / 2 ≤ w)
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
    (hTensor : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, readMatrix (samples v.val i) (r k,s k))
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
      logb 2 ((A:ℝ)*I*H) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) + 1/(U:ℝ)^201 ∧
      7 + 600 * logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - logb 2 A - 2 * logb 2 H ∧
      (rank v i σ:ℝ) / ((A:ℝ)*I*H) ≤ ((U:ℝ)^500)⁻¹)
    (model : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RawModel (Fin (core v i σ)) (Fin (rep v i σ)) n m N ℓ (copies v i σ)
        (rank v i σ) cap err ((samples v i).map σ)), False := by
  obtain ⟨β,hβ,hsample⟩ := asymSample h hk e 1 E A hE
  refine ⟨β + η + 5, by positivity, ?_⟩
  intro power
  obtain ⟨bound,hsymbols⟩ := asymSymbols h hk ((1 + θ) * α / 2) β η power
  filter_upwards [hsample,hsymbols,Q484.ThetaPlace.asymOriginalHalf h hk ha ht ht1 p e C,asymTerms h hk e 1 A,
    asymCharge h hk (mul_pos ht ha) C e,asymRound h hk bound,eventuallyATG h hk (mul_pos ht ha),asymError h hk (show 0 < (1 + θ) * α / 2 by positivity) hβ hη,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 40),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8),
    h.m_top.eventually (eventually_gt_atTop 0),h.D_top.eventually (eventually_ge_atTop 1)]
    with j samp symbols orig terms charge roundBound atg modelError hU hradius hm hD
  intro U u t scale radius cap err F L _ _ _ m n N ℓ hfield hL hdim0 hwidth fw places
    hs K _ embed hdense ultra prime hprime compat originPower T coeff hfit hn0 hover hnorm hint
    hunit w hw₀ hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ hOrig σ₀ hne X₀ hx₀
    Z₀ hz₀ approx reps hsep hweight samples sampleHeight den hneD clear height hH hTensor hSample
    core rep copies rank hdims shape model
  change 40 ≤ U at hU
  change 8 ≤ radius at hradius
  have hm' : 0 < (M j:ℝ) := by exact_mod_cast hm
  have hD' : 1 ≤ (D j:ℝ) := by exact_mod_cast hD
  have hscale : (M j:ℝ) ≤ scale := le_mul_of_one_le_right hm'.le
    (Real.one_le_rpow hD' (by positivity))
  have hp := hm'.trans_le hscale
  let d := Fintype.card (sliceData n m N ℓ)
  let q := upperQ (θ * α) (M j) (D j)
  let Terms := ↥places × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨hbits,hd,hentries⟩ := widthExtras hwidth hdim0 hU
  obtain ⟨hp0,hqScale,origBudget⟩ := orig F n₀ w hfield hOrig hw₀
  have hfield' : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ 1*(M j:ℝ)^e := by
    rw [one_mul]; exact hfield
  obtain ⟨hplaces,hterms⟩ := terms F L p places hs hover hfield' hL
  have hentry := sampleEntryCard hdim0 hwidth
  have hq : (q:ℝ) ≤ scale := hqScale.trans (by change 2 * scale / 3 ≤ scale; linarith)
  obtain ⟨sampleCost,hsize,a,hcount,hsz⟩ := samp (Fin 3 → Fin (m*ℓ) → Fin 2)
    (Fin 2 → Fin d) L F places q t scale sampleHeight hscale hq le_rfl hSample hfield' hentry hplaces hL
  have herr := modelError (Fintype.card (ReadIndex n m N ℓ)) hentry
  have hcharge := charge (m*ℓ) d (Fintype.card (F →ₐ[ℚ] ℂ)) n₀ Z₀ hbits hd
    (fieldExtras hfield) hOrig (by intro i l; rw [hz₀,stationIdentity]; split <;> simp)
  obtain ⟨_,hw,hw',_,hcap⟩ := symbols
  obtain ⟨hB,hcap'⟩ := hcap cap le_rfl
  have h1 : 1 ≤ u := by unfold u; exact_mod_cast (by omega : 1 ≤ U)
  have hU2 : U ≤ U^2 := by nlinarith
  obtain ⟨hprecision,htail⟩ := roundBound (I := Fin (2^U)) (J := Fin (2^U)) (T := Terms)
    (m*ℓ) d t ((2:ℝ)^(-(u^390))) (hbits.trans hU2)
    (hd.trans (Nat.pow_le_pow_right (by decide) hU2)) le_rfl (stateCard hU) hterms
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (pow_le_pow_right₀ h1 (by decide : 380 ≤ 390))))
  have htime : (t:ℝ) ≤ 2*u^100 := by
    unfold t u
    rw [Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hdeg := asymRoundDegree (by omega : 8 ≤ U) (hbits.trans hU2) (le_refl (U^100))
  have htwo := two_norm p q places K embed hover hnorm hunit
  have hwp : 0 < w := lt_of_lt_of_le (by positivity) hw₀
  have hplacesNE : places.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hweight₀
    exact hwp.not_ge hweight₀
  letI : Nonempty ↥places := hplacesNE.to_subtype
  letI : Nonempty (F →ₐ[ℚ] ℂ) := ⟨σ₀⟩
  have hLne : Nonempty L := by
    by_contra hnone
    letI : IsEmpty L := not_nonempty_iff.mp hnone
    let target : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin d) ℝ :=
      Matrix.of fun i l => (stationIdentity i l).re
    have entry (i l) : (target i l : ℂ) = stationIdentity i l := by
      simp only [target, Matrix.of_apply, stationIdentity]
      split <;> simp
    have hentry' (i l) : ‖(target i l : ℂ)‖ ≤ 1 := by
      rw [entry,stationIdentity]
      split <;> simp
    have trace := onePlaceTrace (Z := ℂ) fw q t places hs K embed hdense ultra prime hprime compat
      originPower T scale radius β η hp hradius hη hqScale htwo coeff hfit p hn0 hover hnorm hint
      hunit w hp0 hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ origBudget σ₀ hne
      target (fun l => ∏ i, target (l.1 i) (l.2 i)) (fun _ => rfl) hentry' X₀ hx₀ Z₀
      (fun i l => (hz₀ i l).trans (entry i l).symm) u _ approx hcharge
      (fun _ _ _ => False) (fun _ _ i => isEmptyElim i) (fun _ _ i => isEmptyElim i)
      (fun _ i => isEmptyElim i) sampleHeight den hneD (fun _ i => isEmptyElim i)
      (fun _ i => isEmptyElim i) (fun _ i => isEmptyElim i) (fun _ i => isEmptyElim i)
      sampleCost (fun _ _ => 0) (by simp) (fun _ _ _ => 0) (fun _ i => isEmptyElim i)
      (fun _ _ i => isEmptyElim i) hsize a hcount hsz (β+η+4) (by linarith)
      (fun _ _ _ => 0) (fun _ _ i => isEmptyElim i)
    have hqpos : 0 < q := by
      unfold q upperQ
      exact Nat.ceil_pos.mpr (by positivity)
    have hu2 : 2 ≤ u := by unfold u; exact_mod_cast (by omega : 2 ≤ U)
    have hbound : (2:ℝ)^(-(u^390)) < (2:ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (neg_lt_neg (one_lt_pow₀ (by linarith : 1 < u) (by decide)))
    refine emptyTrace trace hqpos (by change (2:ℝ)^(-(u^390)) + (2:ℝ)^(-(u^390)) < 1; linarith) ?_
    refine ⟨(fun _ _ _ => 0, fun _ _ => ⟨0,hdim0⟩), ?_⟩
    simp [target,stationIdentity]
  letI : Nonempty L := hLne
  have hsteps : 0 < m*ℓ := by
    obtain ⟨v,hv⟩ := hplacesNE
    obtain ⟨ha',_,hh',_,gap,_⟩ := shape v hv (Classical.choice hLne) σ₀
    have hl : 0 ≤ logb 2 U := div_nonneg (Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ U by omega))) (Real.log_nonneg (by norm_num))
    exact stepsOfGap ha' hh' (lt_of_lt_of_le (by linarith only [hl]) gap)
  refine variableObstruction (m := m) (n := n) (N := N) (ℓ := ℓ) (t := t)
    plane hU hsteps hdim0 hwidth htime cap (one_le_pow₀ (by norm_num)) hB hcap'
    fw q places hs K embed hdense ultra prime hprime compat originPower T scale radius β η
    hp hradius hη hqScale htwo coeff hfit p hn0 hover hnorm hint hunit w hp0 hweight₀
    original hA origDen hne0 clear0 n₀ height0 hH₀ origBudget σ₀ hne X₀ hx₀ Z₀ hz₀ u
    ((2:ℝ)^(-(u^390))) approx hcharge reps hsep hweight samples sampleHeight den hneD
    clear height hH hTensor sampleCost hsize a hcount hsz (β + η + 4) (by linarith) err
    (by unfold err; positivity) herr core rep copies rank hdims shape
    (fun v hv i σ hσ => rawModel_register hB hcap' (model v hv i σ hσ)) hw hw'
    (M j) (u^4) hm' ((2:ℝ)^(-(u^350))) (4*u^102) ?_ hprecision htail
  intro value diam hv hv' hd₀ hd₁
  exact atg (m*ℓ) d (2^U) _ Terms value diam diam hdim0 hentries le_rfl hdeg hterms
    hv hv' hd₀ hd₁ hd₁

#print axioms paperObstruction
end Q484.ThetaPlace
