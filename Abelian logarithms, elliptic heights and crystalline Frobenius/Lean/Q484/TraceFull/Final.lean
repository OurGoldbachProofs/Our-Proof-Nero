import Q484.TraceFull.RoundObstruction
import Q484.TraceFull.OnePlace

namespace Q484.TraceFull
open Q484.Quant Q484.Local
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical NumberField
open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t : ℕ} {L σ : Type} [Fintype L]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem onePlaceObstruction {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (fw : Q484.Local.complexBallApproximation F)
    (q : ℕ) (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (originPower : ((Fin t → (Fin 3 → Fin (m*s) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData H m N s))))) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → (Fin 3 → Fin (m*s) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData H m N s))))) → F)
    (scale radius β η : ℝ) (hp : 0 < scale) (hradius : 8 ≤ radius) (hη : 0 ≤ η)
    (hqScale : (q : ℝ) ≤ 2 * scale / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v j, ‖embed v (originPower j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
      (2 : ℝ) ^ (-scale))
    (p : ℕ) [Fact p.Prime] (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖embed v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1)
    (w : ℝ) (hp0 : Real.logb 2 p ≤ scale / 3)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ))
    (original : Matrix (Fin 3 → Fin (m*s) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData H m N s))) F) (hA : ∀ j, originPower j = ∏ k, original (j.1 k) (j.2 k))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (H₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ H₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ H₀)
    (origBudget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * H₀ ≤ w * (scale / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (u a₀ : ℝ) (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → (Fin 3 → Fin (m*s) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData H m N s)))))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → (Fin 3 → Fin (m*s) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData H m N s)))))) *
        (1 + Real.sqrt (Fintype.card ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s))))) * (2 : ℝ)^H₀) ^ t) ≤ a₀)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (sample : ↥places → L → Matrix (Fin 3 → Fin (m*s) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData H m N s))) F) (sampleHeight : ℝ)
    (den : ↥places → L → Ideal (𝓞 F)) (hneD : ∀ v i, den v i ≠ ⊥)
    (clear : ∀ v i r s, IdealClears (den v i) (sample v i r s))
    (height : ∀ v i (σ : F →ₐ[ℚ] ℂ) r s, normalizedLogNorm (den v i) / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample v i r s)‖) ≤ sampleHeight)
    (hH : ∀ v i, normalizedLogNorm (den v i) / Real.log 2 ≤ sampleHeight)
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, sample v i (r k) (s k))
    (sampleCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * sampleHeight ≤ scale * radius ^ (β - 1))
    (coord : (sliceWords m s × sliceEndpoint H m N s) → sliceEndpoint H m N s → E →L[ℂ] ℂ) (hc : ∀ u v, ‖(stationRead coord) u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s,
      (stationRead coord) r s (X v.val i σ) = σ (sample v i r s))
    (frobenius : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ =
      ‖(WithLp.toLp 2 (fun j : (Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s))) => (stationRead coord) j.1 j.2 (X v i σ)) :
        EuclideanSpace ℂ ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s)))))‖)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → (Fin 3 → Fin (m*s) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData H m N s))))))) +
      (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s))))) * (2 : ℝ)^sampleHeight) ≤ scale * radius ^ (β - 1))
    (a : ℝ) (hcount : (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ a)
    (hsz : a + 1 + u ^ 390 ≤ scale * radius ^ β / 2)
    (modelExponent : ℝ) (hExponent : β + η + 3 < modelExponent)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → E)
    (hmodel : ∀ v ∈ places, ∀ i σ, good v i σ →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(scale * radius ^ modelExponent))) 
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (r : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + η + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + η + 2)) ≤ 2^r)
    {Systems : Type} [Nonempty Systems]
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) (ha : 0 < diam) (hb : 0 ≤ base) (hn : ∀ b T, 0 ≤ φ b T)
    (mask : σ → Option Bool) (i₀ i₁ : σ) (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (D : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I I σ)
    (P : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I J σ)
    (Q : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix J I σ)
    (R : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix I (EndIndex (m*s) (Fintype.card (sliceData H m N s))) σ)
    (A : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) I σ)
    (z : σ → ℂ) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) (j : SliceSlot H m N s), good k.1.val k.2.1 k.2.2 → ((A k).map z * gaugeProduct (fun i =>
        (D k (sliceWord H m N s j) i).map z + (P k (sliceWord H m N s j) i).map z *
        (Q k (sliceWord H m N s j) i).map z) (m*s) * (R k).map z)
        (sliceOutput H m N s j) (sliceInput H m N s j) =
        coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
    (upper : ∀ b k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      φ b (chainOutput (fun u i => (D k u i).map w + (P k u i).map w * (Q k u i).map w)
        ((R k).map w) ((A k).map w)) ≤ exp (base * log 2 / diam))
    (precision : ℕ) (overhead : ℝ)
    (value : (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t → ℝ) → ℝ)
    (hvalue : ∀ U, value U = ⨆ b, diam * (log (φ b (grouped (m*s) (Fintype.card (sliceData H m N s)) t U)) / log 2))
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites (m*s)) → Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) (Fin (n * k + 1)) (χ b n))
    (hd : 0 < (Fintype.card (sliceData H m N s))) (hprecisionPos : 0 < (precision : ℝ)) (hq : 0 < q)
    (delta : ℝ) (cmp : twoErrorAt (identityPower (m*s) (Fintype.card (sliceData H m N s)) t) value diam delta)
    {Index : Type*} (S : Finset Index) (cost density len : Index → ℝ)
    (C Hcost γ ε costScale data ideal δ : ℝ)
    (hstep : ∀ i ∈ S, cost i ≤ density i * C + len i * Hcost + len i * ε)
    (hu : ∑ i ∈ S, density i = 1) (hlen : ∑ i ∈ S, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + Hcost ≤ costScale + data + ε)
    (hgap : 1 ≤ costScale - 2 * Hcost)
    (hideal : (1 + γ) * costScale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : precision * Dhalf ≤ q)
    (hY : (t : ℝ) * ideal ≤ value (identityPower (m*s) (Fintype.card (sliceData H m N s)) t))
    (hbaseEq : base = (t : ℝ) * ∑ i ∈ S, cost i)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ value (identityPower (m*s) (Fintype.card (sliceData H m N s)) t) +
      diam * (Real.log (Fintype.card (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) * (value (identityPower (m*s) (Fintype.card (sliceData H m N s)) t) +
      diam * (Real.log (Fintype.card (ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2)
    :
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) I (I ⊕ J)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (r : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree)))
    precision ≤ r * degree →
    (∀ b, SiteSum (siteBasis (m*s) (Fintype.card (sliceData H m N s)) t)
      (PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ))) (φ b)) →
    diam * (log (Fintype.card (PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    False := by
  intro degree mass coeffMass loss hprecision sumSites ho herr
  let target : Matrix (Fin 3 → Fin (m*s) → Fin 2)
      (Fin 2 → Fin (Fintype.card (sliceData H m N s))) ℝ :=
    Matrix.of fun i j => (stationIdentity i j).re
  have entry (i j) : (target i j : ℂ) = stationIdentity i j := by
    simp only [target,Matrix.of_apply,stationIdentity]
    split <;> simp
  have hentry (i j) : ‖(target i j : ℂ)‖ ≤ 1 := by
    rw [entry,stationIdentity]
    split <;> simp
  have href (j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) :
      (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘ streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) j = ∏ k, target (j.1 k) (j.2 k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    simpa only [Function.comp_apply,entry] using stream_identity_prod j
  have trace := onePlaceTrace fw q t places hs K embed hdense ultra prime hprime compat
    originPower T scale radius β η hp hradius hη hqScale htwo coeff hfit p hn0 hover hnorm hint
    hunit w hp0 hweight₀ original hA origDen hne0 clear0 H₀ height0 hH₀ origBudget σ₀ hne
    target (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘ streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) href hentry
    X₀ hx₀ Z₀ (fun i j => (hz₀ i j).trans (entry i j).symm) u a₀ approx charge
    good hconj hweight sample sampleHeight den hneD clear height hH ht sampleCost
    (stationRead coord) hc X site frobenius hsize a hcount hsz modelExponent hExponent Y hmodel
  exact roundObstruction (t := t) good places coord Y hconj hy r B scale radius β η hB hw hw'
    φ diam base ha hb hn mask i₀ i₁ h₀ h₁ D P Q R A z hm hz hr he upper precision overhead
    value hvalue χ mult powSites q hd hprecisionPos hq delta cmp S cost density len C Hcost γ ε
    costScale data ideal δ hstep hu hlen hγ hdim hgap hideal hslack tol Dhalf hD hq' hY
    hbaseEq htol hsmall size small budget a₀ u hprecision sumSites ho herr trace

#print axioms onePlaceObstruction

end Q484.TraceFull
