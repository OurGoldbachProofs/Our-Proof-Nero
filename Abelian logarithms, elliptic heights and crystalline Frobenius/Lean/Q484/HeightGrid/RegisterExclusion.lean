import Q484.HeightGrid.SeriesApproximate
import Q484.HeightGrid.RegisterPaths
import Q484.HeightGrid.ApproximateExclusion
import Q484.HeightGrid.SeriesExclusion
namespace Q484.HeightGrid
open Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)


set_option maxHeartbeats 12500000 in
set_option maxRecDepth 8000 in
theorem register_exclusion (h m₀ N₂ s₀ : ℕ) {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (emb : ∀ v, E₀ →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MvPolynomial (MarkParam I J) F)
    {Term : Type} (series : Ideal (𝓞 F) → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) → (sliceEndpoint h m₀ N₂ s₀) → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (height b decay : ℝ) (hb : 0 ≤ b) (hdecay : 0 < decay) (jetDegree : ℕ)
    (hdeg : (seriesCutOrder decay (markedPrecision height b t)) + jetDegree + fixedDegree row col r f a ≤ d)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      P v i j w = jetCut ((series v i j w).layer c₀) (seriesCutOrder decay (markedPrecision height b t)))
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ (seriesCutOrder decay (markedPrecision height b t)) →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ jetDegree)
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
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))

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
    (ht : 0 < t) (base₀ N₀ factor₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height b t)) degree₀ jetDegree)

    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*(seriesCutOrder decay (markedPrecision height b t)) ≤ cap)
    (h₄ : jetDegree ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (jetLength factor₀ (seriesCutOrder decay (markedPrecision height b t)) degree₀ jetDegree * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    (hnear : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) * radius) ≤ η - tolerance)
    (hbad : ((Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) L σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+jetDegree)) ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)))
    (hpaid : ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) *
        (t * η * (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) ((seriesCutOrder decay (markedPrecision height b t))+jetDegree) + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {S : Type}
    (target : ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀))) → ℝ)
    (j : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀))) (hj : target j = 1)
    (m : ℕ) (hm' : 0 < (m : ℝ)) (hq : 0 < q)
    (value : (((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀))) → ℝ) → ℝ)
    (diam delta : ℝ) (cmp : twoErrorAt target value diam delta)
    (steps : Finset S) (cost u len : S → ℝ) (C H γ ε scale data ideal loss : ℝ)
    (hstep : ∀ i ∈ steps, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ steps, u i = 1) (hlen : ∑ i ∈ steps, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - loss ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + loss ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : value target = t * ideal)
    (α β : ℝ)
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector target - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ _i : MarkParam I J → Fin (t*d+1), ((2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) + (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))) + β ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) × (Fin t → (sliceEndpoint h m₀ N₂ s₀)))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) 
    {Rep Core Test : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    {copies ρ repeatCount : ℕ} (hrepeat : 0 < repeatCount) [Nonempty Test]
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    (digits : ℕ) (entryCap : ℝ) (hcap : 1 + 2 / (2 : ℝ)^digits ≤ entryCap)
    (hw : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) + 2 / (2 : ℝ)^digits ≤ entryCap) (hw' : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) ≤ 2^digits)
    (hmodel : ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i (φ : F →ₐ[L] ℂ),
      RegisterModel Core Rep h m₀ N₂ s₀ copies digits ρ entryCap ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) tolerance
        (Matrix.of fun l k => correctedSite row col r a (φ.restrictScalars ℚ)
          U modulus hmodulus (canonicalFrame U hu₁) hu₁ i (P v l k) (y i))) :
    let s := m₀*s₀
    let width := Fintype.card (sliceData h m₀ N₂ s₀)
    let ord := sliceEntries h m₀ N₂ s₀ t
    let X := sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀
    let Y := sliceEndpoint h m₀ N₂ s₀
    ∀ (φ : Test → ((∀ i, siteBasis s width t i) → ℂ) → ℝ)
    (χ : Test → ∀ n : ℕ, ((∀ i, Fin n → siteBasis s width t i) → ℂ) → ℝ)
    (hn : ∀ b T, 0 ≤ φ b T)
    (powers : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → siteBasis s width t i) (Fin (n * u + 1)) (χ b n))
    (hdiam : 0 < diam) (hbaseCost : 0 ≤ (t * ∑ i ∈ steps, cost i))
    (hv : ∀ Z, value Z = ⨆ b, diam * (Real.log (φ b (fun j => (Z (ord.symm ((groupLegs s width t).symm j)) : ℂ))) / Real.log 2)),
    let K := ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin copies × (Rep × Core)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg →
    (∀ b, SiteSum (siteBasis s width t) (PairedIndex digits deg K) (φ b)) →
    diam * (Real.log (Fintype.card (PairedIndex digits deg K)) / Real.log 2) ≤ overhead →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * entryCap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    (∀ b (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound copies repeatCount s) × Core) (Fin (packingBound copies repeatCount s) × Core) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState Rep Core copies repeatCount s) (gaugeRepeatState Rep Core copies repeatCount s) ℂ)
      (R' : Matrix (gaugeRepeatState Rep Core copies repeatCount s) (EndIndex s width) ℂ)
      (L₁ : Matrix (EndIndex s width) (gaugeRepeatState Rep Core copies repeatCount s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ b (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin repeatCount × Rep) (Fin repeatCount × Rep) ℂ)
        (U w j) + D w j) R' L₁) ≤ Real.exp ((t * ∑ i ∈ steps, cost i) * Real.log 2 / diam)) →
    aeval (projectMarks x) f ≠ 0 := by
  intro s width ord X Y φ χ hn powers powSites hdiam hbaseCost hv K State deg mass hm sumSites ho massBudget bound
  refine approximate_exclusion_budget row col r f a p place x emb t d P series c₀ height b decay hb hdecay
    jetDegree hdeg hp₀ degree A R₀ pos₀ hx₀ hc₀ coeff₀ hA q e den hden hheight mult hmult hc
    imag hi gain rad br cr dr charge hg hr
    hbase hcost fw U ha W Φ radius read polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁
    hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht base₀ N₀ factor₀ degree₀ hbase₀ hN₀
    integral₀ cap h₁ h₂ h₃ h₄ h₅ fieldCost hqcost denCost tolerance htolerance hnear hbad hpaid hint target j hj m hm' hq
    value diam delta cmp steps cost u len C H γ ε scale data ideal loss hstep hu hlen hγ
    hdim hgap hideal hslack overhead tol Dhalf hD hq' hY α β σ₀ M realError realErr hsz herr
    htotal ?_ htol hsmall size small budget
  intro y wy ky near
  have hrad : 0 < rad := lt_of_lt_of_le (by norm_num) hr
  have hw₀ : 1 ≤ ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) := Real.one_le_rpow (by norm_num) (by positivity)
  exact register_paths (I := Rep) (H := Core) (a := copies) (ρ := ρ) hrepeat
    (primesOverFinset place (𝓞 F)) h m₀ N₂ s₀ t m digits ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2)))
    (fun v i (ψ : F →ₐ[L] ℂ) => Matrix.of fun l k => correctedSite row col r a (ψ.restrictScalars ℚ)
      U modulus hmodulus (canonicalFrame U hu₁) hu₁ i (P v l k) (y i))
    value _ overhead β tolerance entryCap hcap hw hw' hw₀ (hmodel y wy ky near)
    φ χ hn powers powSites diam hdiam hbaseCost hv hm sumSites ho massBudget bound

end
end Q484.HeightGrid
