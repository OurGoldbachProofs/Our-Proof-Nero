import Q484.HeightGrid.MarkedExclusion
import Q484.HeightGrid.PhysicalPaths
import Q484.HeightGrid.WordEndpoint
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 12000000 in
theorem physical_exclusion {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    (emb : ∀ v, E₀ →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    {Term : Type} (series : Ideal (𝓞 F) → X → Y → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (cut jetDegree : ℕ)
    (hdeg : cut + jetDegree + fixedDegree row col r f a ≤ d)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      P v i j w = jetCut ((series v i j w).layer c₀) cut)
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ cut →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ jetDegree)
    (A : Matrix X Y F) (B δ ratio : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v) (hδ : ∀ v, δ v ≤ B v)
    (hr₀ : ∀ v, 0 ≤ ratio v) (hr₁ : ∀ v, ratio v < 1)
    (tail : ∀ v, B v * (ratio v)^(cut+1) ≤ δ v)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (pos₀ : ∀ v j, 0 ≤ R₀ v j)
    (hx₀ : ∀ v j, ‖emb v (x (.inl j))‖ ≤ R₀ v (.inl j) * ratio v)
    (hc₀ : ∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * ratio v)
    (coeff₀ : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j w h,
      ∀ b ∈ (series v.val i j w).terms h,
      ‖eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).jet h b))‖ * ∏ l, R₀ v ((series v.val i j w).index h b l) ≤ B v)
    (hA : ∀ v i j, algebraMap F (receiveField F p place v) (A i j) = ∑ w,
      (∑' h, eval (emb v ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v))
        ((series v.val i j w).layer c₀ h))) *
      pureCoordinates (2*r) (direction I J (receiveField F p place v)) w)
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (height : ℝ) (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (hsmallLoc : ∀ v, (2 : ℝ)^height * (δ v * B v ^ t) ≤ 1)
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
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ cut degree₀ jetDegree)

    (disc : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * Real.logb 2 ((jetDenominator base₀ N₀ factor₀ cut degree₀ jetDegree * gridDenominator row col r f a : ℕ) : ℝ) ≤ charge)
    (arch : Ideal (𝓞 F) → (F →ₐ[ℚ] ℂ) → ℝ)
    (arch₀ : ∀ v σ, 0 ≤ arch v σ)
    (arch₁ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ σ i j,
      ∑ w, nodeMass σ (t*d+1) (P v i j w) *
        nodeMass σ (t*d+1) (coefficients row col r f a F w) ≤ arch v σ)
    (frame : ℝ) (frame₀ : 0 ≤ frame)
    (frame₁ : ∀ i j, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) (t*d+1) ((shearPoly row col).adjugate i k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k j‖ ≤ frame)
    (estimates : ∀ v ∈ primesOverFinset place (𝓞 F),
      (∀ σ ∈ Finset.univ.filter (pairedProlongation (F := F) L), ∀ i j,
        (∑ w, nodeMass σ (t*d+1) (P v i j w)) *
          ((Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) * radius) ≤ η) ∧
      (∑ σ ∈ Finset.univ.filter (fun j => ¬ pairedProlongation (F := F) L j),
        Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) * arch v σ ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)) ∧
      (∑ σ ∈ Finset.univ.filter (pairedProlongation (F := F) L), Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (arch v σ + 1) ^ t)) ≤ (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {S : Type}
    (target : ((Fin t → X) × (Fin t → Y)) → ℝ)
    (j : (Fin t → X) × (Fin t → Y)) (hj : target j = 1)
    (m : ℕ) (hm' : 0 < (m : ℝ)) (hq : 0 < q)
    (value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ)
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
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → X) × (Fin t → Y) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
    (htotal : α + (∑ v ∈ (primesOverFinset place (𝓞 F)), ∑ _i : MarkParam I J → Fin (t*d+1), ((2 : ℝ) ^ (-(gain * rad ^ br) + gain * rad ^ (br - 1)) + (2 : ℝ) ^ (-(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)))) + β ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) 
    {Rep Block Test : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Block] [DecidableEq Block]
    {width ρ repeatCount : ℕ} (hrepeat : 0 < repeatCount) [Nonempty Test]
    [Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ))]
    (s dim digits : ℕ)
    (order : ((Fin t → X) × (Fin t → Y)) ≃ ChainEntries s dim t)
    (input output : X × Y → EndIndex s dim) (word : X × Y → Fin s → Fin 2)
    (hpos : ∀ u i,
      let z := order.symm ((groupLegs s dim t).symm u)
      let j := (z.1 i,z.2 i)
      input j = u (.inl 0) i ∧ output j = u (.inl 1) i ∧ word j = fun width => u (.inr width) i)
    (cap : ℝ) (hcap : 1 + 2 / (2 : ℝ)^digits ≤ cap)
    (hw : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) + 2 / (2 : ℝ)^digits ≤ cap) (hw' : ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2))) ≤ 2^digits)
    (φ : Test → ((∀ i, siteBasis s dim t i) → ℂ) → ℝ)
    (χ : Test → ∀ n : ℕ, ((∀ i, Fin n → siteBasis s dim t i) → ℂ) → ℝ)
    (hn : ∀ b T, 0 ≤ φ b T)
    (powers : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → siteBasis s dim t i) (Fin (n * u + 1)) (χ b n))
    (hdiam : 0 < diam) (hb : 0 ≤ (t * ∑ i ∈ steps, cost i))
    (hv : ∀ Z, value Z = ⨆ b, diam * (Real.log (φ b (fun j => (Z (order.symm ((groupLegs s dim t).symm j)) : ℂ))) / Real.log 2)) :
    let K := ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ)
    let State := Fin width × (Rep × Block)
    let deg := 1 + t*(2 + 2*s)
    let mass := (Fintype.card K : ℝ) * (Fintype.card (StationPath s State (State ⊕ Fin ρ)) : ℝ)^t
    m ≤ digits * deg →
    (∀ b, SiteSum (siteBasis s dim t) (PairedIndex digits deg K) (φ b)) →
    diam * (Real.log (Fintype.card (PairedIndex digits deg K)) / Real.log 2) ≤ overhead →
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((deg : ℝ) * (2 / (2 : ℝ)^digits) * cap^deg))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (digits : ℝ) + 1))^deg) / (2 : ℝ)^m) ≤ β →
    ∀ (c : K → ℕ → Fin 2 → Fin width → Matrix Block Block ℂ)
      (P₁ : K → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
      (Q₁ : K → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ)
      (R₁ : K → Matrix State (EndIndex s dim) ℂ)
      (left : K → Word I J r → Matrix (EndIndex s dim) State ℂ),
    (∀ k j b h i l, EntryRange digits cap (c k j b h i l)) →
    (∀ k j b i l, EntryRange digits cap (P₁ k j b i l)) →
    (∀ k j b i l, EntryRange digits cap (Q₁ k j b i l)) →
    (∀ k i l, EntryRange digits cap (R₁ k i l)) →
    (∀ (k : K) i l,
      let sizeLeft := ((Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) *
        (‖gridTensor row col r U f a (some k.2.1)‖ + radius)) * ∑ w, ‖left k w i l‖
      sizeLeft + 2 / (2 : ℝ)^digits ≤ cap ∧ sizeLeft ≤ 2^digits) →
    (∀ k : ↥(primesOverFinset place (𝓞 F)) × (MarkParam I J → Fin (t*d+1)) × (F →ₐ[L] ℂ), ∀ j w,
      (left k w * gaugeProduct (fun i => assignedBlocks (repeatedInput Rep (c k i (chainLetter (word j) i))) +
        P₁ k i (chainLetter (word j) i) * Q₁ k i (chainLetter (word j) i)) s * R₁ k) (output j) (input j) =
      (k.2.2.restrictScalars ℚ) (eval (fun l => gridNode F (k.2.1 l)) (P k.1.val j.1 j.2 w))) →
    (∀ b (U : (Fin s → Fin 2) → ℕ →
        Matrix (Fin (packingBound width repeatCount s) × Block) (Fin (packingBound width repeatCount s) × Block) ℂ)
      (D : (Fin s → Fin 2) → ℕ → Matrix (gaugeRepeatState Rep Block width repeatCount s) (gaugeRepeatState Rep Block width repeatCount s) ℂ)
      (R₁' : Matrix (gaugeRepeatState Rep Block width repeatCount s) (EndIndex s dim) ℂ)
      (L₁ : Matrix (EndIndex s dim) (gaugeRepeatState Rep Block width repeatCount s) ℂ),
      (∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin s), (D w i.val).rank ≤ ρ) →
      φ b (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin repeatCount × Rep) (Fin repeatCount × Rep) ℂ)
        (U w j) + D w j) R₁' L₁) ≤ Real.exp ((t * ∑ i ∈ steps, cost i) * Real.log 2 / diam)) →
    aeval (projectMarks x) f ≠ 0 := by
  intro K State deg mass hm sumSites ho massBudget c P₁ Q₁ R₁ left hc₁ hp hq₁ hR hleft raw bound
  refine marked_exclusion row col r f a p place x emb t d P series c₀ cut jetDegree hdeg hp₀ degree
    A B δ ratio hB hd hδ hr₀ hr₁ tail R₀ pos₀ hx₀ hc₀ coeff₀ hA q e den hden height hheight
    mult hmult hc hsmallLoc imag hi gain rad br cr dr charge hg hr hbase hcost fw U ha W Φ radius read
    polar modulus hmodulus v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁
    η hη hη' ht base₀ N₀ factor₀ degree₀ hbase₀ hN₀ integral₀ disc arch arch₀ arch₁ frame frame₀
    frame₁ estimates hint target j hj m hm' hq value diam delta cmp steps cost u len C H γ ε scale
    data ideal loss hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY α β σ₀ M
    realError realErr hsz herr htotal ?_ htol hsmall size small budget
  intro y _ _ near
  let L' := fun k : K => wordEndpoint row col r a U modulus hmodulus (canonicalFrame U hu₁)
    hu₁ k.2.1 (left k) (y k.2.1)
  refine physical_paths (I := Rep) (H := Block) (a := width) (ρ := ρ) hrepeat
    (primesOverFinset place (𝓞 F)) s dim t m digits _ _ value _ overhead β order input output word hpos
    cap hcap hw hw' φ χ hn powers powSites diam hdiam hb hv hm sumSites ho massBudget
    c P₁ Q₁ R₁ L' hc₁ hp hq₁ hR ?_ ?_ bound
  · intro k i l
    exact wordEndpoint_range row col r a U modulus hmodulus (canonicalFrame U hu₁) hu₁ k.2.1
      (left k) (y k.2.1) (exists_frame U hu₁).choose_spec f frame radius frame₀ frame₁
      (near k.2.1) digits cap i l (hleft k i l)
  · intro k j
    exact wordEndpoint_apply row col r a U modulus hmodulus (canonicalFrame U hu₁) hu₁ k.2.1
      (left k) (y k.2.1) (k.2.2.restrictScalars ℚ) (P k.1.val j.1 j.2) _ (R₁ k)
      (output j) (input j) (raw k j)

end
end Q484.HeightGrid
