import Q484.HeightGrid.ScaledStationExclusion
import Q484.Scales.UpperEnvelope

namespace Q484.HeightGrid
open Filter Q484.Scales Q484.Stopping
open Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)


set_option maxHeartbeats 1000000 in
theorem station_error_bounds {t : ℕ} {W B G η tolerance radius jet frame arch countBad countPaid size : ℝ}
    (hw : 0 ≤ W) (hb : ((t : ℝ) + 3) * W ≤ B)
    (hη : 0 ≤ η) (hηG : η ≤ (2:ℝ)^(-G)) (hto : tolerance ≤ η / 2)
    (hr : 0 ≤ radius) (hr' : radius ≤ η / (2 * ((2:ℝ)^W * (2:ℝ)^W)))
    (hj : 0 ≤ jet) (hf : 0 ≤ frame) (ha : 0 ≤ arch) (hs : 0 ≤ size)
    (hn : 0 ≤ countBad) (hp : 0 ≤ countPaid)
    (hj' : jet ≤ (2:ℝ)^W) (hf' : frame ≤ (2:ℝ)^W) (ha' : arch + 1 ≤ (2:ℝ)^W)
    (hs' : size ≤ (2:ℝ)^W) (hn' : countBad ≤ (2:ℝ)^W) (hp' : countPaid ≤ (2:ℝ)^W)
    (ht : (t:ℝ) ≤ (2:ℝ)^W) :
    jet * (frame * radius) ≤ η - tolerance ∧
    countBad * (size * arch ^ t) ≤ (2:ℝ)^B ∧
    countPaid * (size * ((t:ℝ) * η * (arch + 1)^t)) ≤ (2:ℝ)^(-G + 2*B) := by
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have hpow : ((2:ℝ)^W)^t = (2:ℝ)^(W * (t:ℝ)) := by rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (2:ℝ)^W * ((2:ℝ)^W * (η / (2 * ((2:ℝ)^W * (2:ℝ)^W)))) := by gcongr
      _ = η / 2 := by field_simp
      _ ≤ η - tolerance := by linarith only [hto]
  · have harch : arch ≤ (2:ℝ)^W := by linarith only [ha']
    calc
      _ ≤ (2:ℝ)^W * ((2:ℝ)^W * ((2:ℝ)^W)^t) := by gcongr
      _ = (2:ℝ)^(W + (W + W * (t:ℝ))) := by
        rw [hpow, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hb, hw])
  · calc
      _ ≤ (2:ℝ)^W * ((2:ℝ)^W * ((2:ℝ)^W * (2:ℝ)^(-G) * ((2:ℝ)^W)^t)) := by gcongr
      _ = (2:ℝ)^(W + (W + ((W + -G) + W * (t:ℝ)))) := by
        rw [hpow]
        simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hb, hB])

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8000 in
theorem station_error_exclusion_residual {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ)
    {κ : ℕ} (hk : 0 < κ) {a₀ : ℝ} (ha₀ : 0 < a₀) (C₀ : ℝ) (hC₀ : 40 ≤ C₀)
    (base₀ factor₀ e₀ E₁ : ℕ) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (idx : ℕ) (hidx : denominatorCutoff paper hk ha₀ C₀ hC₀ base₀ factor₀
      (gridDenominator row col r f a) e₀ E₁ A₀ hA₀ ≤ idx)
    (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (emb : ∀ v, E₀ →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    {Term : Type} (series : Ideal (𝓞 F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (height b decay : ℝ) (hb : 0 ≤ b) (hdecay : 0 < decay)
    (hdeg : (seriesCutOrder decay (markedPrecision height b t)) + (jetOrder (μ idx)) + fixedDegree row col r f a ≤ d)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      P v i j w = jetCut ((series v i j w).layer c₀) (seriesCutOrder decay (markedPrecision height b t)))
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ (seriesCutOrder decay (markedPrecision height b t)) →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ (jetOrder (μ idx)))
    (A : Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) (sliceEndpoint h m₀ N₂ s₀) F)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (pos₀ : ∀ v j, 0 ≤ R₀ v j)
    (hx₀ : ∀ v j, ‖emb v (x (.inl j))‖ ≤ R₀ v (.inl j) * (2 : ℝ)^(-decay))
    (hc₀ : ∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * (2 : ℝ)^(-decay))
    (coeff₀ : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w h,
      ∀ idx ∈ (series v.val i j w).terms h,
      ‖eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).jet h idx))‖ * ∏ l, R₀ v ((series v.val i j w).index h idx l) ≤ (2 : ℝ)^b)
    (hA : ∀ v i j, ‖algebraMap F (receiveField F p place v) (A i j) - ∑ w,
      (∑' h, eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).layer c₀ h))) *
      pureCoordinates (2*r) (direction I J (receiveField F p place v)) w‖ ≤ (2 : ℝ)^(-40 * markedPrecision height b t))
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal (upperQ a₀ (μ idx) (Δ idx)) (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -((upperQ a₀ (μ idx) (Δ idx)) : ℝ))

    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (D₁ l₁ k₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ ha read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ k₁) (hk₂ : k₁ ≤ 2*l₁) (hL₁ : t*d+1 ≤ k₁^D₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus u c) x ∈ W)
    (hrad₁ : ((2:ℝ)^(k₁^4))⁻¹ ≤ radius)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ht : 0 < t) (N₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height b t)) degree₀ (jetOrder (μ idx)))

    (hNscale : N₀ ≤ (μ idx)^e₀)
    (hcutScale : (seriesCutOrder decay (markedPrecision height b t) : ℝ) ≤
      (μ idx : ℝ) * smoothR (μ idx)^C₀)
    (hdegreeScale : (degree₀ : ℝ) ≤ (μ idx : ℝ) * smoothR (μ idx)^C₀)
    (htScale : (t : ℝ) ≤ (auxU κ (μ idx) : ℝ)^100)
    (hfieldScale : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ A₀ * (μ idx : ℝ)^E₁)
    (hcharge : 3 * ((upperQ a₀ (μ idx) (Δ idx)) : ℝ) ≤ charge)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    (henv : (eventually_atTop.1 (paper.upper_envelope hk ha₀ C₀)).choose ≤ idx)
    (R : ℝ) (hR : R = (μ idx : ℝ) * smoothR (μ idx)^C₀)
    (hηG : η ≤ (2:ℝ)^(-(gain * rad^dr))) (hto : tolerance ≤ η / 2)
    (hradius : radius ≤ η / (2 * ((2:ℝ)^R * (2:ℝ)^R)))
    (hjet : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+(jetOrder (μ idx))) ≤ (2:ℝ)^R)
    (hframe : (Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) ≤ (2:ℝ)^R)
    (harch : archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+(jetOrder (μ idx))) + 1 ≤ (2:ℝ)^R)
    (hsize : Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) ≤ (2:ℝ)^R)
    (hemb : (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) ≤ (2:ℝ)^R)
    (htpow : (t:ℝ) ≤ (2:ℝ)^R)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {stationScale : ℝ} {Γ : Type*} [Nonempty Γ] (family : StationFamily (m₀*s₀) stationScale Γ)
    (target : ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀))) → ℝ)
    (j : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀))) (hj : target j = 1)
    (m : ℕ) (hm' : 0 < (m : ℝ)) (hq : 0 < (upperQ a₀ (μ idx) (Δ idx)))
    (hidentity : target ∘ (sliceEntries h m₀ N₂ s₀ t).symm =
      identityPower (m₀*s₀) (Fintype.card (sliceData h m₀ N₂ s₀)) t)
    (hwidth : 0 < (Fintype.card (sliceData h m₀ N₂ s₀)))
    (hdU : (Real.log (Fintype.card (sliceData h m₀ N₂ s₀)) / Real.log 2) ≤ stationScale)
    (htU : (t : ℝ) ≤ 2 * stationScale ^ 100)
    (diag : family.diagonals (Fintype.card (sliceData h m₀ N₂ s₀)) t)
    (atg : family.comparison (Fintype.card (sliceData h m₀ N₂ s₀)) t)
    (C aux γ : ℝ)
    (hγeq : γ = (Real.sqrt (1 + 4 * ((stationScale ^ 20)⁻¹)^2) - 1) / 2)
    (hdim : C + aux ≤ ((m₀*s₀ : ℕ) : ℝ) + (Real.log (Fintype.card (sliceData h m₀ N₂ s₀)) / Real.log 2) + (stationScale ^ 100)⁻¹)
    (hgap : 1 ≤ ((m₀*s₀ : ℕ) : ℝ) - 2 * aux)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ (upperQ a₀ (μ idx) (Δ idx)))
    (htol₀ : 0 ≤ tol)
    (hbudget : ((3 / Real.log 2) * tol + Dhalf⁻¹) * stationScale^102 ≤ 1)
    (α β : ℝ)
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector target - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-((upperQ a₀ (μ idx) (Δ idx)) : ℤ)) * M ≤ α)
    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ _i : MarkParam I J → Fin (t*d+1), ((2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) + (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))) + β ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (budget : 1 + family.scale * (Real.log 3 / Real.log 2) + overhead < t * γ / 2)
    {Rep Core : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    {copies ρ repeatCount : ℕ} (hrepeat : 0 < repeatCount)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hstation : C ≤ stationScale) (hstation₀ : 0 ≤ C) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin repeatCount × Rep) : ℝ) ≤ Real.exp (C * Real.log 2))
    (haux : (Fintype.card (Fin (packingBound copies repeatCount (m₀*s₀)) × Core) : ℝ) ≤ Real.exp (aux * Real.log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin repeatCount × Rep) : ℝ) *
      Fintype.card (Fin (packingBound copies repeatCount (m₀*s₀)) × Core) * (stationScale ^ 500)⁻¹)
    (digits : ℕ) (entryCap : ℝ) (hcap : 1 + 2 / (2 : ℝ)^digits ≤ entryCap)
    (hw : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) + 2 / (2 : ℝ)^digits ≤ entryCap) (hw' : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) ≤ 2^digits)
    {Internal Wave : Type} [Fintype Internal] [DecidableEq Internal]
    (terms : ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (i : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ),
      Nonempty (PolynomialRegister F Internal Core (Fin copies) Rep (MarkParam I J) Wave
        h m₀ N₂ s₀ digits ρ entryCap ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) tolerance
        (φ.restrictScalars ℚ).toRingHom (fun j => gridNode F (i j))
        (Matrix.of fun l k => correctedSite row col r a (φ.restrictScalars ℚ)
          U modulus hmodulus (canonicalFrame U hu₁) hu₁ i (P v l k) (y i)))) :
    let s := m₀*s₀
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    let K := ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin copies × (Rep × Core)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg →
    family.scale * (Real.log (Fintype.card (PairedIndex digits deg K)) / Real.log 2) ≤ overhead →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    aeval (projectMarks x) f ≠ 0 := by
  have hRpos : 0 ≤ R := by
    rw [hR]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  obtain ⟨_, _, _, _, _, hqmax⟩ :=
    (eventually_atTop.1 (paper.upper_envelope hk ha₀ C₀)).choose_spec idx henv
  rw [← hR] at hqmax
  have hcapR : ((t:ℝ) + 3) * R ≤ gain * rad ^ (br - 1) := by
    have hmul := mul_le_mul_of_nonneg_left htScale hRpos
    have hu : 0 ≤ (auxU κ (μ idx) : ℝ)^350 := by positivity
    linarith only [hmul, hu, hqmax, hcharge, hcost, hRpos, mul_nonneg hRpos (Nat.cast_nonneg (α := ℝ) t)]
  have hcount (p : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred p] :
      ((Finset.univ.filter p).card : ℝ) ≤ (2:ℝ)^R := by
    exact le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hemb
  have hj0 : 0 ≤ jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+(jetOrder (μ idx))) :=
    mul_nonneg (globalMass_nonneg _ _) (by positivity)
  have hf0 := frameBudget_nonneg row col U (t*d+1)
  have ha0 := archBudget_nonneg row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+(jetOrder (μ idx)))
  obtain ⟨hnear,hbad,hpaid⟩ := station_error_bounds hRpos hcapR hη hηG hto
    (le_trans (by positivity) hrad₁) hradius hj0 (by positivity) ha0 (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hjet hframe harch hsize
    (hcount (fun σ => ¬ pairedProlongation (F := F) L σ))
    (hcount (pairedProlongation (F := F) L)) htpow
  rw [← mul_assoc (2:ℝ) gain (rad ^ (br - 1))] at hpaid
  exact scaled_station_exclusion_residual (Rep := Rep) (Core := Core) (Internal := Internal) (Wave := Wave)
    (copies := copies) (ρ := ρ) (repeatCount := repeatCount)
    row col r f a paper hk ha₀ C₀ hC₀ base₀ factor₀ e₀ E₁ A₀ hA₀ idx hidx h m₀ N₂ s₀ p place x emb t d P series c₀ height b decay hb hdecay
    hdeg hp₀ degree A R₀ pos₀ hx₀ hc₀ coeff₀ hA e den hden hheight mult hmult hc
    imag hi gain rad br cr dr charge hg hr
    hbase hcost fw U ha W Φ radius read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁
    hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht N₀ degree₀ hbase₀ hN₀
    integral₀ hNscale hcutScale hdegreeScale htScale hfieldScale hcharge tolerance htolerance hnear hbad hpaid hint family target j hj m hm' hq
    hidentity hwidth hdU htU diag atg C aux γ hγeq hdim hgap overhead tol Dhalf hD hq' htol₀ hbudget
    α β σ₀ M realError realErr hsz herr htotal htol hsmall budget hrepeat lower tree extn wires
    hstation hstation₀ haux₀ hcard haux hrank digits entryCap hcap hw hw' terms

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8000 in
theorem station_error_exclusion {μ Δ : ℕ → ℕ} (paper : PaperScale μ Δ)
    {κ : ℕ} (hk : 0 < κ) {a₀ : ℝ} (ha₀ : 0 < a₀) (C₀ : ℝ) (hC₀ : 40 ≤ C₀)
    (base₀ factor₀ e₀ E₁ : ℕ) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (idx : ℕ) (hidx : denominatorCutoff paper hk ha₀ C₀ hC₀ base₀ factor₀
      (gridDenominator row col r f a) e₀ E₁ A₀ hA₀ ≤ idx)
    (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (emb : ∀ v, E₀ →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    {Term : Type} (series : Ideal (𝓞 F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (height b decay : ℝ) (hb : 0 ≤ b) (hdecay : 0 < decay)
    (hdeg : (seriesCutOrder decay (markedPrecision height b t)) + (jetOrder (μ idx)) + fixedDegree row col r f a ≤ d)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      P v i j w = jetCut ((series v i j w).layer c₀) (seriesCutOrder decay (markedPrecision height b t)))
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ (seriesCutOrder decay (markedPrecision height b t)) →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ (jetOrder (μ idx)))
    (A : Matrix (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) (sliceEndpoint h m₀ N₂ s₀) F)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (pos₀ : ∀ v j, 0 ≤ R₀ v j)
    (hx₀ : ∀ v j, ‖emb v (x (.inl j))‖ ≤ R₀ v (.inl j) * (2 : ℝ)^(-decay))
    (hc₀ : ∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * (2 : ℝ)^(-decay))
    (coeff₀ : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w h,
      ∀ idx ∈ (series v.val i j w).terms h,
      ‖eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).jet h idx))‖ * ∏ l, R₀ v ((series v.val i j w).index h idx l) ≤ (2 : ℝ)^b)
    (hA : ∀ v i j, algebraMap F (receiveField F p place v) (A i j) = ∑ w,
      (∑' h, eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).layer c₀ h))) *
      pureCoordinates (2*r) (direction I J (receiveField F p place v)) w)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal (upperQ a₀ (μ idx) (Δ idx)) (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -((upperQ a₀ (μ idx) (Δ idx)) : ℝ))

    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (D₁ l₁ k₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ ha read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ k₁) (hk₂ : k₁ ≤ 2*l₁) (hL₁ : t*d+1 ≤ k₁^D₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus u c) x ∈ W)
    (hrad₁ : ((2:ℝ)^(k₁^4))⁻¹ ≤ radius)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ht : 0 < t) (N₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height b t)) degree₀ (jetOrder (μ idx)))

    (hNscale : N₀ ≤ (μ idx)^e₀)
    (hcutScale : (seriesCutOrder decay (markedPrecision height b t) : ℝ) ≤
      (μ idx : ℝ) * smoothR (μ idx)^C₀)
    (hdegreeScale : (degree₀ : ℝ) ≤ (μ idx : ℝ) * smoothR (μ idx)^C₀)
    (htScale : (t : ℝ) ≤ (auxU κ (μ idx) : ℝ)^100)
    (hfieldScale : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ A₀ * (μ idx : ℝ)^E₁)
    (hcharge : 3 * ((upperQ a₀ (μ idx) (Δ idx)) : ℝ) ≤ charge)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    (henv : (eventually_atTop.1 (paper.upper_envelope hk ha₀ C₀)).choose ≤ idx)
    (R : ℝ) (hR : R = (μ idx : ℝ) * smoothR (μ idx)^C₀)
    (hηG : η ≤ (2:ℝ)^(-(gain * rad^dr))) (hto : tolerance ≤ η / 2)
    (hradius : radius ≤ η / (2 * ((2:ℝ)^R * (2:ℝ)^R)))
    (hjet : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+(jetOrder (μ idx))) ≤ (2:ℝ)^R)
    (hframe : (Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) ≤ (2:ℝ)^R)
    (harch : archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+(jetOrder (μ idx))) + 1 ≤ (2:ℝ)^R)
    (hsize : Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) ≤ (2:ℝ)^R)
    (hemb : (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) ≤ (2:ℝ)^R)
    (htpow : (t:ℝ) ≤ (2:ℝ)^R)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {stationScale : ℝ} {Γ : Type*} [Nonempty Γ] (family : StationFamily (m₀*s₀) stationScale Γ)
    (target : ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀))) → ℝ)
    (j : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀))) (hj : target j = 1)
    (m : ℕ) (hm' : 0 < (m : ℝ)) (hq : 0 < (upperQ a₀ (μ idx) (Δ idx)))
    (hidentity : target ∘ (sliceEntries h m₀ N₂ s₀ t).symm =
      identityPower (m₀*s₀) (Fintype.card (sliceData h m₀ N₂ s₀)) t)
    (hwidth : 0 < (Fintype.card (sliceData h m₀ N₂ s₀)))
    (hdU : (Real.log (Fintype.card (sliceData h m₀ N₂ s₀)) / Real.log 2) ≤ stationScale)
    (htU : (t : ℝ) ≤ 2 * stationScale ^ 100)
    (diag : family.diagonals (Fintype.card (sliceData h m₀ N₂ s₀)) t)
    (atg : family.comparison (Fintype.card (sliceData h m₀ N₂ s₀)) t)
    (C aux γ : ℝ)
    (hγeq : γ = (Real.sqrt (1 + 4 * ((stationScale ^ 20)⁻¹)^2) - 1) / 2)
    (hdim : C + aux ≤ ((m₀*s₀ : ℕ) : ℝ) + (Real.log (Fintype.card (sliceData h m₀ N₂ s₀)) / Real.log 2) + (stationScale ^ 100)⁻¹)
    (hgap : 1 ≤ ((m₀*s₀ : ℕ) : ℝ) - 2 * aux)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ (upperQ a₀ (μ idx) (Δ idx)))
    (htol₀ : 0 ≤ tol)
    (hbudget : ((3 / Real.log 2) * tol + Dhalf⁻¹) * stationScale^102 ≤ 1)
    (α β : ℝ)
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector target - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-((upperQ a₀ (μ idx) (Δ idx)) : ℤ)) * M ≤ α)
    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ _i : MarkParam I J → Fin (t*d+1), ((2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) + (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))) + β ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (budget : 1 + family.scale * (Real.log 3 / Real.log 2) + overhead < t * γ / 2)
    {Rep Core : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    {copies ρ repeatCount : ℕ} (hrepeat : 0 < repeatCount)
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hstation : C ≤ stationScale) (hstation₀ : 0 ≤ C) (haux₀ : 0 ≤ aux)
    (hcard : (Fintype.card (Fin repeatCount × Rep) : ℝ) ≤ Real.exp (C * Real.log 2))
    (haux : (Fintype.card (Fin (packingBound copies repeatCount (m₀*s₀)) × Core) : ℝ) ≤ Real.exp (aux * Real.log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin repeatCount × Rep) : ℝ) *
      Fintype.card (Fin (packingBound copies repeatCount (m₀*s₀)) × Core) * (stationScale ^ 500)⁻¹)
    (digits : ℕ) (entryCap : ℝ) (hcap : 1 + 2 / (2 : ℝ)^digits ≤ entryCap)
    (hw : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) + 2 / (2 : ℝ)^digits ≤ entryCap) (hw' : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) ≤ 2^digits)
    {Internal Wave : Type} [Fintype Internal] [DecidableEq Internal]
    (terms : ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (i : MarkParam I J → Fin (t*d+1)) (φ : F →ₐ[L] ℂ),
      Nonempty (PolynomialRegister F Internal Core (Fin copies) Rep (MarkParam I J) Wave
        h m₀ N₂ s₀ digits ρ entryCap ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) tolerance
        (φ.restrictScalars ℚ).toRingHom (fun j => gridNode F (i j))
        (Matrix.of fun l k => correctedSite row col r a (φ.restrictScalars ℚ)
          U modulus hmodulus (canonicalFrame U hu₁) hu₁ i (P v l k) (y i)))) :
    let s := m₀*s₀
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    let K := ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin copies × (Rep × Core)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg →
    family.scale * (Real.log (Fintype.card (PairedIndex digits deg K)) / Real.log 2) ≤ overhead →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    aeval (projectMarks x) f ≠ 0 := by
  exact station_error_exclusion_residual (Rep := Rep) (Core := Core) (Internal := Internal) (Wave := Wave)
    row col r f a paper hk ha₀ C₀ hC₀ base₀ factor₀ e₀ E₁ A₀ hA₀ idx hidx
    h m₀ N₂ s₀ p place x emb t d P series c₀ height
    b decay hb hdecay hdeg hp₀ degree A R₀ pos₀ hx₀ hc₀ coeff₀ (fun v i j => by rw [hA v i j, sub_self, norm_zero]; positivity)
    e den hden hheight mult hmult hc imag hi gain rad br cr dr
    charge hg hr hbase hcost fw U ha W Φ radius read polar modulus
    hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁
    prev hW₁ stable hrad₁ η hη hη' ht N₀ degree₀ hbase₀ hN₀ integral₀ hNscale
    hcutScale hdegreeScale htScale hfieldScale hcharge tolerance htolerance henv R hR hηG hto hradius hjet
    hframe harch hsize hemb htpow hint family target j hj m hm' hq hidentity
    hwidth hdU htU diag atg C aux γ hγeq hdim hgap overhead tol Dhalf
    hD hq' htol₀ hbudget α β σ₀ M realError realErr hsz herr htotal htol
    hsmall budget hrepeat lower tree extn wires hstation hstation₀ haux₀ hcard haux hrank digits
    entryCap hcap hw hw' terms

end
end Q484.HeightGrid


