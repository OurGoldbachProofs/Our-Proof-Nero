import Q484.ExtensionsFull.Ready
import Q484.ExtensionsFull.Choose
import Q484.ExtensionsFull.Frob
import Q484.TraceFull.DirectOnePlace
import Q484.TraceFull.Variable
import Q484.TraceFull.VariableChoose
import Q484.TraceFull.PlanarBase
import Q484.TraceFull.StateSize
import Q484.TraceFull.AsymDims
import Q484.TraceFull.AsymATG

namespace Q484.TraceFull
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
variable {F L : Type} [Field F] [NumberField F] [Fintype L]

theorem variableObstruction {t digits m n N ℓ U : ℕ} {B : ℝ}
    {Γ : Type*} (plane : PlanarInput Γ) (hU : 40 ≤ U) (hsteps : 0 < m*ℓ)
    (hdim0 : 0 < Fintype.card (sliceData n m N ℓ))
    (hwidth : ((m*ℓ : ℕ):ℝ) + logb 2 (Fintype.card (sliceData n m N ℓ)) ≤ (U:ℝ)/2)
    (htime : (t:ℝ) ≤ 2*(U:ℝ)^100)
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
      RegisterModel (Fin (core v i σ)) (Fin (rep v i σ)) n m N ℓ (copies v i σ) digits
        (rank v i σ) B cap err ((samples v i).map σ))
    (hw : (2 : ℝ)^(scale * radius^(β + η + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + η + 2)) ≤ 2^digits)
    (precision : ℕ) (overhead : ℝ)
    (hprecisionPos : 0 < (precision : ℝ)) (tol Dhalf : ℝ)
    (hatg : ∀ value diam : ℝ, 0 ≤ value → value ≤ 10 * t * (U:ℝ) → 0 ≤ diam → diam ≤ 3 →
      ATGBudget precision q (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t digits
        (1 + t * (2 + 2*(m*ℓ))) (↥places × L × (F →ₐ[ℚ] ℂ))
        value diam diam ((sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2) tol Dhalf overhead) :
    let State := Fin (2^U)
    let degree := 1 + t * (2 + 2*(m*ℓ))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*ℓ) State (State ⊕ State)) : ℝ)^t
    let coeffMass := mass * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
      (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * B^degree)))
    precision ≤ digits * degree →
    a₀ + (2 : ℝ) ^ (-(u ^ 390)) + (loss +
      Real.sqrt (Fintype.card (StationStreams (m*ℓ) (Fintype.card (sliceData n m N ℓ)) t)) *
        (2 * coeffMass / (2 : ℝ)^precision)) ≤ tol →
    False := by
  intro State degree mass coeffMass loss hprecision htail
  let good := fun v i => represented (reps v i)
  have stable (v) (_ : v ∈ places) (i : L) := represented_stable (reps v i)
  have wt (v) (hv : v ∈ places) (i : L) :
      radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ) := by
    unfold good
    rw [represented_card _ (hsep v hv i), Nat.cast_mul, Nat.cast_ofNat]
    exact hweight v hv i
  obtain ⟨Y,hy,hmodel⟩ := chooseVariableModels places samples reps core rep copies rank hsep hdims model
  let Terms := ↥places × L × (F →ₐ[ℚ] ℂ)
  let d := Fintype.card (sliceData n m N ℓ)
  let I := fun k : Terms => Fin (rep k.1.val k.2.1 k.2.2)
  let H := fun k : Terms => Fin (core k.1.val k.2.1 k.2.2)
  let A := fun k : Terms => copies k.1.val k.2.1 k.2.2
  let ρ := fun k : Terms => rank k.1.val k.2.1 k.2.2
  have data (k : Terms) : 0 < A k ∧ 0 < Fintype.card (I k) ∧ 0 < Fintype.card (H k) ∧
      logb 2 ((A k:ℝ)*Fintype.card (I k)*Fintype.card (H k)) ≤ ((m*ℓ:ℕ):ℝ) + logb 2 d + 1/(U:ℝ)^201 ∧
      7 + 600 * logb 2 U ≤ ((m*ℓ:ℕ):ℝ) - logb 2 (A k) - 2 * logb 2 (Fintype.card (H k)) ∧
      (ρ k:ℝ) / ((A k:ℝ)*Fintype.card (I k)*Fintype.card (H k)) ≤ ((U:ℝ)^500)⁻¹ := by
    simpa only [I,H,Fintype.card_fin] using shape k.1.val k.1.property k.2.1 k.2.2
  have dims (k : Terms) := node_dimensions (data k).1 (data k).2.1 (data k).2.2.1
    hdim0 (by omega : 2 ≤ U) hwidth (data k).2.2.2.1 (data k).2.2.2.2.1 (data k).2.2.2.2.2
  have embeddings (k : Terms) := stateEmbeddings (data k).1 (data k).2.1 (data k).2.2.1
    hdim0 hU hwidth (data k).2.2.2.1 (data k).2.2.2.2.2
  choose r c aux hrepeat hc₀ haux₀ hc hdim hgap hcard haux hrank using dims
  letI := plane.inhabitedSystems
  have hu : 40 ≤ (U:ℝ) := by exact_mod_cast hU
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hdim0)
  have hl : 0 ≤ log d / log 2 := div_nonneg (log_nonneg hd₁) (log_pos (by norm_num)).le
  change ((m*ℓ:ℕ):ℝ) + log d / log 2 ≤ (U:ℝ)/2 at hwidth
  have hsU : ((m*ℓ:ℕ):ℝ) ≤ U := by linarith
  have hdU : log d / log 2 ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) (m*ℓ)]
  let family := plane.stations hsteps hu hsU
  let G := imageSystem family.chain d t
  let value := stationObjective family d t
  let γ := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
  let base := value (identityPower (m*ℓ) d t) - t * γ / 2
  obtain ⟨hb,_,hexp⟩ := planarBase plane hsteps hu hsU hdim0 hdU htime (γ := γ) rfl
  have cmp := (stationObjective_bounds family d t hdim0 hdU htime
    (family.diagonals_of_whole plane.shared d t) (family.comparison_of_whole plane.comparison hdim0 t)).1
  have hg : 0 ≤ γ := by
    have h1 := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + 4 * (((U:ℝ)^20)⁻¹)^2 by exact le_add_of_nonneg_right (by positivity))
    rw [Real.sqrt_one] at h1
    exact div_nonneg (sub_nonneg.mpr h1) (by norm_num)
  have hv : 0 ≤ value (identityPower (m*ℓ) d t) :=
    le_trans (by positivity) (sub_nonneg.mp hb)
  have budget := hatg _ _ hv (planarValueUpper plane hsteps hu hsU hdim0 hdU t)
    family.bounds.1.le (family.bounds.2.trans (by norm_num))
  obtain ⟨D,P,Q,R,A₀,z,hm,hz,hr,he,upper⟩ :=
    variable_mask (I := I) (H := H) (A := A) (ρ := ρ) (t := t) hrepeat family c aux
      plane.lower plane.tree (family.localExtension_of_supportLaw plane.support)
      (family.wireValues_of_allWires plane.binary) hc hc₀ haux₀ hcard haux hrank cap hC hB hd
      (fun k : Terms => good k.1.val k.2.1 k.2.2) (fun k => Y k.1.val k.2.1 k.2.2)
      (fun k hk => (hmodel k.1.val k.1.property k.2.1 k.2.2 hk).1)
      (fun k => Classical.choice (embeddings k).1) (fun k => Classical.choice (embeddings k).2)
      base (fun k => hexp _ _ (hdim k) (hgap k))
  refine directOnePlace (H := n) (m := m) (N := N) (s := ℓ) (t := t)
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
    family.bounds.1 hb (fun b => (G b).nonneg _)
    (unionMask (fun _ : Terms => (entryMask : EntryLabels Unit digits B → Option Bool))) (.inl false) (.inl true) rfl rfl D P Q R A₀ z hm hz hr ?_ upper
    precision overhead value (stationObjective_eq family d t)
    (fun b j => (G b).value (fun i => Fin j → siteBasis (m*ℓ) d t i))
    (fun b => (G b).power _) (fun b _ _ => (G b).siteSum _ _)
    hdim0 hprecisionPos budget.hq family.scale cmp γ (by unfold base; exact le_of_eq (sub_add_cancel _ _))
    tol Dhalf budget.hD budget.hq' budget.htol budget.hsmall budget.size budget.small budget.budget
    hprecision (fun b => (G b).siteSum _ _) budget.ho htail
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

#print axioms variableObstruction
end Q484.TraceFull
