import Q484.ExtensionsFull.Ready
import Q484.ExtensionsFull.Choose
import Q484.ExtensionsFull.Frob
import Q484.TraceFull.Final

namespace Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
variable {F L : Type} [Field F] [NumberField F] [Fintype L]

theorem representative_obstruction {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ r t digits m n N ℓ : ℕ} {B : ℝ} (hrepeat : 0 < r) {U : ℝ} {Γ : Type*} [Nonempty Γ]
    (family : StationFamily (m*ℓ) U Γ) (c aux : ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hc : c ≤ U) (hc₀ : 0 ≤ c) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r (m*ℓ)) × H) : ℝ) ≤ exp (aux * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r (m*ℓ)) × H) * (U ^ 500)⁻¹)
    (cap : ℝ) (hC : 1 ≤ cap) (hB : cap + 2 / (2 : ℝ)^digits ≤ B)
    (hd : cap ≤ 2^digits)
    (fw : Q484.Local.complexBallApproximation F)
    (q : ℕ) (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (originPower : ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) → F)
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
    (original : Matrix (Fin 3 → Fin (m*ℓ) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))) F) (hA : ∀ j, originPower j = ∏ k, original (j.1 k) (j.2 k))
    (origDen : Ideal (𝓞 F)) (hne0 : origDen ≠ ⊥)
    (clear0 : ∀ i j, IdealClears origDen (original i j)) (n₀ : ℝ)
    (height0 : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm origDen / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (original i j)‖) ≤ n₀)
    (hH₀ : normalizedLogNorm origDen / Real.log 2 ≤ n₀)
    (origBudget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * n₀ ≤ w * (scale / 3 - Real.logb 2 p))
    (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (X₀ : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))
    (hx₀ : ∀ σ i j, X₀ σ (i,j) = σ (original i j))
    (Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) (hz₀ : ∀ i j, Z₀ (i,j) = stationIdentity i j)
    (u a₀ : ℝ) (approx : ‖X₀ σ₀ - Z₀‖ ≤ (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖)
    (charge : Real.sqrt (Fintype.card ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))) *
      (t * ((2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) * (1 + (2 : ℝ) ^ (-(u ^ 400)) * ‖Z₀‖) ^ t) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
      (Real.sqrt (Fintype.card ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ)))))) *
        (1 + Real.sqrt (Fintype.card ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) * (2 : ℝ)^n₀) ^ t) ≤ a₀)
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
    (sampleCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * sampleHeight ≤ scale * radius ^ (β - 1))
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → (Fin 3 → Fin (m*ℓ) → Fin 2)) × (Fin t → (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))))) +
      (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card ((Fin 3 → Fin (m*ℓ) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData n m N ℓ))))) * (2 : ℝ)^sampleHeight) ≤ scale * radius ^ (β - 1))
    (a : ℝ) (hcount : (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ a)
    (hsz : a + 1 + u ^ 390 ≤ scale * radius ^ β / 2)
    (modelExponent : ℝ) (hExponent : β + η + 3 < modelExponent)
    (err : ℝ) (herr₀ : 0 ≤ err)
    (herr : Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) * err ≤
      (2 : ℝ) ^ (-(scale * radius ^ modelExponent)))
    (model : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
      RegisterModel H I n m N ℓ A digits ρ B cap err ((samples v i).map σ))
    (hw : (2 : ℝ)^(scale * radius^(β + η + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + η + 2)) ≤ 2^digits)
    (precision : ℕ) (overhead : ℝ)
    (value : (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t → ℝ) → ℝ)
    (hvalue : value = planeValue (systemValue (imageSystem family.chain
      (Fintype.card (sliceData n m N ℓ)) t) (Fintype.card (sliceData n m N ℓ)) t) family.scale)
    (hdim0 : 0 < (Fintype.card (sliceData n m N ℓ))) (hprecisionPos : 0 < (precision : ℝ)) (hq : 0 < q)
    (delta : ℝ) (cmp : twoErrorAt (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) value family.scale delta)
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
    (hY : (t : ℝ) * ideal ≤ value (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t))
    (hbaseEq : (t : ℝ) * (∑ i : Fin (m*ℓ+1), edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) U) U c aux i.val) = (t : ℝ) * ∑ i ∈ S, cost i)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ value (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) +
      family.scale * (Real.log (Fintype.card (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) * (value (identityPower (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t) +
      family.scale * (Real.log (Fintype.card (ChainEntries (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2)
    :
    let State := Fin A × (I × H)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*ℓ) State (State ⊕ Fin ρ)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    family.scale * (log (Fintype.card (PairedIndex digits degree (↥places × L × (F →ₐ[ℚ] ℂ)))) / log 2) ≤ overhead →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    False := by
  intro State degree mass coeffMass loss hprecision ho htail
  let good := fun v i => represented (reps v i)
  have stable (v) (_ : v ∈ places) (i : L) := represented_stable (reps v i)
  have wt (v) (hv : v ∈ places) (i : L) :
      radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ) := by
    unfold good
    rw [represented_card _ (hsep v hv i), Nat.cast_mul, Nat.cast_ofNat]
    exact hweight v hv i
  obtain ⟨Y,hy,hmodel⟩ := choose_models places samples reps hsep model
  let Terms := ↥places × L × (F →ₐ[ℚ] ℂ)
  obtain ⟨D,P,Q,R,A₀,z,hm,hz,hr,he,upper⟩ :=
    register_mask (t := t) hrepeat family c aux lower tree extn wires hc hc₀ haux₀
      hcard haux hrank cap hC hB hd (fun k : Terms => good k.1.val k.2.1 k.2.2)
      (fun k => Y k.1.val k.2.1 k.2.2)
      (fun k hk => (hmodel k.1.val k.1.property k.2.1 k.2.2 hk).1)
  let d := Fintype.card (sliceData n m N ℓ)
  let G := imageSystem family.chain d t
  let base := (t : ℝ) * ∑ i : Fin (m*ℓ+1), edgeExpense (m*ℓ) (stationAbscissa (m*ℓ) U) U c aux i.val
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds family.hs
    (le_trans (by norm_num : (8 : ℝ) ≤ 40) family.hu) family.hsU
  refine onePlaceObstruction (H := n) (m := m) (N := N) (s := ℓ) (t := t)
    fw q places hs K embed hdense ultra prime hprime compat originPower T
    scale radius β η hp hradius hη hqScale htwo coeff hfit p hn0 hover hnorm hint hunit
    w hp0 hweight₀ original hA origDen hne0 clear0 n₀ height0 hH₀ origBudget σ₀ hne X₀ hx₀
    Z₀ hz₀ u a₀ approx charge good stable wt
    (fun v i => Matrix.of fun a b => readMatrix (samples v.val i) (a,b))
    sampleHeight den hneD clear height hH ht sampleCost (sliceRead n m N ℓ)
    stationRead_sliceRead_norm (fun v i σ => sliceVector ((samples v i).map σ)) ?_ ?_
    hsize a hcount hsz modelExponent hExponent (fun v i σ => sliceVector (Y v i σ))
    ?_ ?_ digits B (by linarith [show 0 ≤ 2 / (2:ℝ)^digits by positivity]) hw hw'
    (fun b => (G b).value (siteBasis (m*ℓ) d t)) family.scale base
    family.bounds.1 (edgeExpense_nonneg hc₀ haux₀ hend hmono) (fun b => (G b).nonneg _)
    entryMask (.inl false) (.inl true) rfl rfl D P Q R A₀ z hm hz hr ?_ upper
    precision overhead value ?_
    (fun b j => (G b).value (fun i => Fin j → siteBasis (m*ℓ) d t i))
    (fun b => (G b).power _) (fun b _ _ => (G b).siteSum _ _)
    hdim0 hprecisionPos hq delta cmp S cost density len C Hcost γ ε costScale data ideal δ
    hstep hu hlen hγ hdim hgap hideal hslack tol Dhalf hD hq' hY hbaseEq htol hsmall size small budget
    hprecision (fun b => (G b).siteSum _ _) ho htail
  · intro v i σ a b
    rw [stationRead_sliceRead]
    rfl
  · intro v hv i σ
    simp only [stationRead_sliceRead, Prod.mk.eta]
  · intro v hv i σ hσ
    exact (sliceVector_error _ _ herr₀ (hmodel v hv i σ hσ).2).trans herr
  · intro v hv i σ hσ a b
    rw [sliceRead_apply, sliceRead_apply,hy v hv i σ hσ]
  · intro k j hk
    rw [sliceRead_apply]
    exact he k j hk
  · intro X
    rw [hvalue]
    rfl

#print axioms representative_obstruction
end Q484.ExtensionsFull
