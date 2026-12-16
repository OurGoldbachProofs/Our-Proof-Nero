import Q484.Main.PhysicalWordObstruction
import Q484.Criterion.CorrectedObstruction
import Q484.Main.PhysicalWordGoal
import Q484.Criterion.RegisterObstruction
import Q484.Criterion.WholeReceivingGoal
import Q484.Division.ReceiveFW

namespace Q484.Criterion
open Q484.Division Q484.Upper Q484.General
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option maxHeartbeats 8500000 in
def PhysicalWordConflict {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [NeZero N] [Nonempty (sliceData H m₀ N s₀)]
    (bits U M r T₀ t d : ℕ) (B₀ y m prec height coeffMass : ℝ) (J : Ideal (𝓞 F))
    {Ξ : Type} (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
    (digitsOf : Fin (m₀*s₀) × Bool → ℤ → List Ξ) (power : ℕ) : Prop :=
    let s := primesOverFinset place (𝓞 F)
    ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧
      normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((m₀*s₀ : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
    let B := max 1 ((Fintype.card I : ℝ)^(m₀*s₀+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B₀) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T₀+1) + 2 / (2 : ℝ)^bits))^(m₀*s₀))
    let ε := 1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s₀ m₀ H a‖^2)
    let Node := V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)
    ∀
    (hm_bits : (bits : ℝ) ≤ m)

    (q : ℕ)
    (gain : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
      (((Ideal.span {(p : ℤ)}).ramificationIdx' place * (Ideal.span {(p : ℤ)}).inertiaDeg' place : ℕ) : ℝ) /
        (Module.finrank ℚ Base : ℝ) * (prec - Real.logb 2 p))

    (small : m ≤ 10 * prec)
    (budget : 2 * m * (((m₀*s₀ : ℕ) : ℝ) + 2) * ((0 : ℝ) + (0 + 1 : ℝ) * t + 1) ≤ 29 * prec)
    (htpos : 0 < t)
    (scale radius β γ η cost : ℝ) (hscale : 0 < scale) (hrad : 2 ≤ radius)
    (hbase : radius ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (hcost : cost ≤ scale * radius ^ (β - 1))
    (hbudget : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (((m₀*s₀+2 : ℕ) : ℝ) * (2 * bits + height / Real.log 2)) ≤ cost)
    (err : ℝ) (hd0 : 0 ≤ err) (hd1 : err ≤ 1),
    let good := pairedProlongation (F := F) L
    let size := t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1
    let opBound := coeffMass * (max 1 (size : ℝ)) ^ d
    let cap := (3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) *
      ((Fintype.card I : ℝ)^(m₀*s₀+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
        (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
          (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
            (2^(2*U+2*M+T₀+1) + 2 / (2 : ℝ)^bits))^(m₀*s₀))
    ∀ (hbad : ((Finset.univ.filter (fun τ : F →ₐ[ℚ] ℂ => ¬ good τ)).card : ℝ) *
      (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * cap ^ t) ≤
      (2 : ℝ) ^ (scale * radius ^ (β - 1)))
    (hgood : ((Finset.univ.filter good).card : ℝ) *
      (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * (t * err * (cap + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(scale * radius ^ η) + 2 * scale * radius ^ (β - 1))),
    let gridSize := t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1
    let err₀ := (2 : ℝ) ^ (-(scale * radius ^ β) + scale * radius ^ (β - 1)) +
        (2 : ℝ) ^ (-(scale * radius ^ η) + scale * radius ^ (β + γ + 2) +
          2 * scale * radius ^ (β - 1))
    ∀
    (roundBits : ℕ) (hround : 0 < (roundBits : ℝ)) (hq : 0 < q)
    {Γ Rep Core : Type} [Nonempty Γ] {level : ℝ} (family : StationFamily (m₀*s₀) level Γ)
    (hdU : log (Fintype.card (sliceData H m₀ N s₀)) / log 2 ≤ level)
    (htlo : level^100 ≤ (t : ℝ)) (hthi : (t : ℝ) ≤ 2 * level^100)
    (diag : family.diagonals (Fintype.card (sliceData H m₀ N s₀)) t)
    (atg : family.comparison (Fintype.card (sliceData H m₀ N s₀)) t)
    (stationC stationH saving : ℝ)
    (hc : 0 ≤ stationC) (hh : 0 ≤ stationH) (hcl : stationC ≤ level)
    (hg : saving = (sqrt (1 + 4 * ((level^20)⁻¹)^2) - 1) / 2)
    (hdim : stationC + stationH ≤ ((m₀*s₀ : ℕ) : ℝ) + log (Fintype.card (sliceData H m₀ N s₀)) / log 2 + (level^100)⁻¹)
    (hgap : 1 ≤ ((m₀*s₀ : ℕ) : ℝ) - 2 * stationH)
    (tol Dhalf : ℝ) (hD : 0 < Dhalf) (hq' : roundBits * Dhalf ≤ q)
    (htol₀ : 0 ≤ tol) (hsmall₀ : ((3 / log 2) * tol + Dhalf⁻¹) * level^102 ≤ 1)
    [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    {Copies : Type} [Fintype Copies] [DecidableEq Copies]
    (m₂ regU r₁ : ℕ)
    (encode : Fin (m₀*s₀) × Bool → ((Fin power → ℤ) ⊕ Finset (Fin power)) → Ξ)
    (bound B₁ b₁ α W : ℝ)
    (fiber : ∀ v ∈ s, ∀ (node : Node) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode Core Copies Rep regU r₁ y bound B₁ b₁ α)
    (hB₁ : 0 ≤ B₁) (hb : 0 ≤ bound) (hW : 1 ≤ W) (hα : 0 ≤ α)
    (hwide : b₁ + α ≤ W) (hpower : 0 < power) (hcostR : r ≤ r₁)
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep₀ : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∃ c : Fin power → ℤ, digitsOf t z = (digitLetters m₂ c).map (encode t))
    (rankWidth repeatFactor : ℕ) (hrep : 0 < repeatFactor)
    (hwidth : ⌊(Fintype.card Copies:ℝ)*Fintype.card Rep*Fintype.card Core*((regU:ℝ)^500)⁻¹⌋₊ ≤ rankWidth)
    (digits : ℕ) (entryBound : ℝ) (hentry : 1 ≤ entryBound)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ entryBound)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (modelCap : ℝ) (hmc : 1 ≤ modelCap)
    (hmce : modelCap + 2 / (2 : ℝ)^digits ≤ entryBound) (hmcd : modelCap ≤ 2^digits),
    let copies := Fintype.card Copies
    let dim := Fintype.card I
    let shiftError := ((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((power * (3 * 2^power) : ℕ) : ℝ) * (dim * W)^(power * (3 * 2^power)) * α))
    let scaleBound := 3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    let R := (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T₀+1) + 2 / (2 : ℝ)^bits) + shiftError) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    let coreBound := ((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card Core:ℝ) * B₁)^(power * (3 * 2^power)))
    ((dim : ℝ) * bound + 1)^2 * R + coreBound ≤ modelCap →
    (dim : ℝ) * R * ((dim : ℝ)^(m₀*s₀) * ((m₀*s₀+1 : ℕ) : ℝ) * R^(m₀*s₀)) * shiftError ≤ err →
    let Terms := ↥s × Node × (F →ₐ[L] ℂ)
    let steps := m₀*s₀
    let ι := Fin copies × (Rep × Core)
    let Low := Fin rankWidth
    let Paths := StationPath steps ι (ι ⊕ Low)
    let degree := 1 + t * (2 + 2 * steps)
    let pathCount := (Fintype.card Terms : ℝ) * (Fintype.card Paths : ℝ)^t
    let mass := pathCount * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t)) *
        (2 * (pathCount * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * entryBound^degree)))
    ∀ [Nonempty Terms]
    (hprecision : roundBits ≤ digits*degree)
    (b₀ : ℝ) (cardBits : ℕ) (hcardBits : (cardBits : ℝ) ≤ level^2)
    (hdigits : digits * degree ≤ 2^cardBits) (hterms : Fintype.card Terms ≤ 2^cardBits)
    (lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v})
    (tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : family.localExtension) (wires : family.wireValues)
    (hcard : (Fintype.card (Fin repeatFactor × Rep) : ℝ) ≤ exp (stationC * log 2))
    (haux : (Fintype.card (Fin (packingBound copies repeatFactor steps) × Core) : ℝ) ≤ exp (stationH * log 2))
    (hrank : (rankWidth : ℝ) ≤ (Fintype.card (Fin repeatFactor × Rep) : ℝ) *
      Fintype.card (Fin (packingBound copies repeatFactor steps) × Core) * (level ^ 500)⁻¹)
    (htail : loss + Real.sqrt (Fintype.card (StationStreams (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t)) *
      (2 * mass / (2 : ℝ)^roundBits) ≤ b₀)
    (herr : Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * (t * ε * (1 + ε) ^ t) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * B ^ t) + (∑ _v ∈ s, ∑ _i : V → Fin gridSize, err₀) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1),
    False

set_option maxHeartbeats 8500000 in
theorem physicalWordNumeric {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (fw : complexBallApproximation F)
    [NeZero N] {Y Y₀ : Type}
    [Fintype Y] [DecidableEq Y]
    [Fintype Y₀] [DecidableEq Y₀]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (e : I ≃ Fin H × Y) (f : (Fin m₀ → Fin N) ↪ Y₀)
    (A₀ : Matrix Y Y₀ ℂ) (D : Matrix Y₀ Y ℂ)
    {b : ℝ} (hda : D * A₀ = 1)
    (ha : ∀ i k, ‖A₀ i k‖ ≤ b) (hd' : ∀ i k, ‖D i k‖ ≤ b)
    (y : ℝ) (E : Fin (m₀*s₀) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A₀ D t u) - E t u).rank : ℝ) ≤ ρ)
    (he₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ₀ (Z t u i j)‖ ≤ δ)
    (hM : (N : ℝ)^m₀ * b ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + B₀) ≤ 2^T₀)
    (hrank : ∀ t : Fin (m₀*s₀) × Bool,
      H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m₀-1)) +
          (waveIndices y).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits₀ : P₀+U+(2*U+2*M+T₀+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m₀*s₀+1 ≤ U)
    (hu₀ : 1024 ≤ U) (hm₀ : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P₀)
    (hx : 0 ≤ y) (hx' : (U:ℝ)^1203 ≤ y^3)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (hden₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B₀) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ (τ : F →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B₀)
    (t d : ℕ)
    {Ξ : Type} (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
    (digitsOf : Fin (m₀*s₀) × Bool → ℤ → List Ξ) (power : ℕ)
    (hlen : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      (digitsOf t z).length ≤ power * (3 * 2^power))
    (x : ∀ v, V → receiveField F p place v) (m prec height coeffMass : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)
    (henv : jointEnvelope (K := F) (fun z => ∃ v : ↥(primesOverFinset place (𝓞 F)), ∃ L : List Ξ,
      L.length ≤ power * (3 * 2^power) ∧
      ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z) height)
    (hfamily : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ L : List Ξ, L.length ≤ power * (3 * 2^power) → ∀ i j,
      let f := (L.map (letters v)).prod i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ b ∈ f.support, ‖τ (f.coeff b)‖ ≤ coeffMass)
    (hmass : 0 ≤ coeffMass)
    (hlocal : ∀ v t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-40*prec)) (algebraMap F (receiveField F p place v) (Z t z i j))
        (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
          (((digitsOf t z).map (letters v.val)).prod i j)))) :
    PhysicalWordConflict (H := H) (m₀ := m₀) (s₀ := s₀) (N := N) (L := L)
      p place bits U M r T₀ t d B₀ y m prec height coeffMass J letters digitsOf power := by
  unfold PhysicalWordConflict
  obtain ⟨model,reg⟩ := physicalWordObstruction (L := L) p place fw σ₀ imag himag bits
    e f A₀ D hda ha hd' y E Z hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀ hp hx hx'
    J hJ hden₀ hB hall t d letters digitsOf power hlen x m prec height coeffMass hm hprec henv hfamily hlocal
  have h := correctedObstruction (L := L) (H := H) (m₀ := m₀) (s₀ := s₀) (N := N)
    p place bits U M r T₀ t d B₀ y m prec height J Z _ _ _ reg
  unfold CorrectedObstruction at h
  have one : (1 : Matrix I I F).map (C : F →+* MvPolynomial V F) = 1 := by
    ext i j
    by_cases he : i = j <;> simp [Matrix.one_apply,he]
  have z0 : (0 : Matrix I I F).map (C : F →+* MvPolynomial V F) = 0 := by ext; simp
  intro s
  obtain ⟨u,w,c,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,hAllPlaces,obs⟩ := h
  refine ⟨G,hG,hlog,?_⟩
  intro B ε Node hm_bits q gain small budget htpos scale radius β γ η cost hscale hrad hbase hcost hbud
    err hd0 hd1 good size opBound cap hbad hgood gridSize err₀ roundBits hround hq
    Γ Rep Core iΓ level family hdU htlo hthi diag atg stationC stationH saving hC hH hcl hg hdim hgap
    tol Dhalf hD hq' htol₀ hsmall₀ ir dr ic dc Copies icp dcp m₂ regU r₁ encode
    bound B₁ b₁ α W fiber hB₁ hb hW hα hwide hpower hcostR hmem hrep₀ rankWidth repeatFactor hrep
    hwidth digits entryBound hentry hw₁ hw' modelCap hmc hmce hmcd copies dim shiftError scaleBound R coreBound hcap herr₀
    Terms steps ι Low Paths degree pathCount mass loss instTerms hprecision
    b₀ cardBits hcardBits hdigits hterms lower tree extn wires hcard haux hrank'
    htail herr htol hsmall'
  have hs : 0 ≤ scaleBound := by unfold scaleBound; positivity
  have models := model (L := L) (size := size) (m₂ := m₂) (Core := Core) (A := Copies) (Rep := Rep)
    G encode regU r₁ y bound B₁ b₁ α W out input w c digitsOf u fiber hW hα hwide hpower hu
    hmem hrep₀ hAllPlaces hcR hcostR entryBound modelCap
    err scaleBound digits rankWidth hb hB₁ hs hmass hwidth hmce hmcd hcap herr₀
  refine obs hm_bits q gain small budget htpos scale radius β γ η cost hscale hrad hbase hcost hbud
    err hd0 hd1 coeffMass 0 hmass le_rfl ?_ ?_ ?_ ?_ ?_ roundBits hround hq (Rep := Rep)
    (Core := Core) family hdU htlo hthi diag atg stationC stationH saving hC hH hcl hg hdim hgap
    tol Dhalf hD hq' htol₀ hsmall₀ copies rankWidth repeatFactor hrep digits entryBound hentry hw₁ hw' modelCap hmc hmce hmcd
    ?_ hprecision b₀ cardBits hcardBits hdigits hterms lower tree extn wires hcard haux hrank'
    htail herr htol hsmall'
  · simp only [one,Matrix.mul_one]
    exact fun v hv t z hz i j => (hfamily v hv _ (hlen t z hz) i j).1
  · simp only [one,Matrix.mul_one]
    exact fun v hv t z hz τ i j => (hfamily v hv _ (hlen t z hz) i j).2 τ
  · intros; simp
  · simpa only [cap,opBound,add_zero] using hbad
  · simpa only [cap,opBound,add_zero] using hgood
  · simpa only [one,z0,Matrix.mul_one,add_zero] using models

end Q484.Criterion
