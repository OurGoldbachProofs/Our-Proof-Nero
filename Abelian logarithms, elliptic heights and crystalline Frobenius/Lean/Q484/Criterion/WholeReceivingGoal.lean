import Q484.Criterion.WholeReceivingStationJet
import Q484.Division.Disc

namespace Q484.Criterion
open Q484.Division
set_option maxRecDepth 5000
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 8500000 in
def WholeReceivingGoal {P : Type} [Field P] [CharZero P] {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {k : ℕ} (period : ℂ) (periods : Matrix V V ℂ) (anchor : V → ℤ)
    (test : MvPolynomial V ℚ) (point : V → P)
    (Φ : PowerSpace V k →L[ℂ] ℂ) (S : Set ((Fin k → Letter V) → ℤ))
    (primes : Finset ℕ) (aux exponent : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [NeZero N] [Nonempty (sliceData H m₀ N s₀)]
    (bits U M r T₀ t d : ℕ) (B₀ y m prec height : ℝ) (J : Ideal (𝓞 F))
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F) : Prop :=
    let s := primesOverFinset place (𝓞 F)
    let K := receiveField F p place
    let grid : Ideal (𝓞 F) → V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1) → F := fun _ _ i => (i.val : F)

    ∃ u : Fin (m₀*s₀) × Bool → ℕ → ℤ,
    ∃ w : Fin (m₀*s₀) × Bool → ℕ → F,
    ∃ c : Fin (m₀*s₀) × Bool → Matrix I I F,
    ∃ out : Matrix (sliceEndpoint H m₀ N s₀) I F, ∃ input : Matrix I (sliceEndpoint H m₀ N s₀) F,
    ∃ G : Ideal (𝓞 F), G ≠ ⊥ ∧
      normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((m₀*s₀ : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
      (∀ t (τ : F →+* ℂ), ((c t).map τ).rank ≤ r) ∧
      (∀ t k, k ∈ waveIndices y → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) ∧
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k)) ∧
      (∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (c t i j)) ∧
      (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j)) ∧
      (∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j)) ∧
      Q484.Tensor.WholeHeight bits U M T₀ r w c out input ∧
    let B := max 1 ((Fintype.card I : ℝ)^(m₀*s₀+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B₀) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T₀+1) + 2 / (2 : ℝ)^bits))^(m₀*s₀))
    let ε := 1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s₀ m₀ H a‖^2)
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • Z t (u t k)) + c
    let op : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F) :=
      fun v t z => shift v t z * (corr v t z).map C + (lift v t z).map C
    let poly := fun v t =>
      (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (u t k)) + (c t).map C
    let endpoint := sliceMatrix ops word out input
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let nodes := fun (v : ↥s) (u : V) (r : Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) => (algebraMap F (K v)) (grid v.val u r)
    let A := fun ij : SlicePaths H m₀ N s₀ t => pathTensor endpoint ij.1 ij.2
    let target := identityPower (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t ∘ sliceEntries H m₀ N s₀ t
    let Node := V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)
    let T := fun (v : Ideal (RingOfIntegers F)) (a : V → Fin (t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1)) (ij : SlicePaths H m₀ N s₀ t) =>
      pathTensor ((term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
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
    (model : 𝓞 F → Ideal (𝓞 F) → Node → (F →ₐ[L] ℂ) →
      (Fin (m₀*s₀) → Bool) × sliceEndpoint H m₀ N s₀ → sliceEndpoint H m₀ N s₀ → ℂ)
    (err : ℝ) (hd0 : 0 ≤ err) (hd1 : err ≤ 1),
    let coord := pairCoord (I := (Fin (m₀*s₀) → Bool) × sliceEndpoint H m₀ N s₀)
      (J := sliceEndpoint H m₀ N s₀)
    let sampleMatrix := fun (a : 𝓞 F) v (k : Node) => algebraMap (𝓞 F) F a •
      (term v).map (eval (fun u => grid v u (k u)))
    let X := fun a v k => embeddedCoordinates (fun i j => sampleMatrix a v k i j)
    let Y₁ := fun a v k => pairedCoordinates (model a v k)
    let good := pairedProlongation (F := F) L
    let bound := fun a : 𝓞 F => ∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤
      3 * (2 : ℝ) ^ discCost (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    let valid := fun (a : 𝓞 F) (v : Ideal (𝓞 F)) (k : Node) (z : F) =>
      ‖rawVector z ((algebraMap (𝓞 F) F a)^t • T v k) -
        ∑ τ ∈ Finset.univ.filter good, τ z • sampleTensorFrob coord t (Y₁ a v k τ)‖ ≤
        (2 : ℝ) ^ (-(scale * radius ^ β) + scale * radius ^ (β - 1)) +
        (2 : ℝ) ^ (-(scale * radius ^ η) + scale * radius ^ (β + γ + 2) +
          2 * scale * radius ^ (β - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))
    (∀ a ∈ G, a ≠ 0 → bound a → ∀ v ∈ s, ∀ k : Node,
      (∀ (φ : F →ₐ[L] ℂ) i j, ‖φ (sampleMatrix a v k i j) - model a v k φ i j‖ ≤ err) ∧
      (∑ τ ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * ‖X a v k τ‖ ^ t) ≤
        (2 : ℝ) ^ (scale * radius ^ (β - 1)) ∧
      (∑ τ ∈ Finset.univ.filter good,
        Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) *
          (t * err * (‖X a v k τ‖ + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(scale * radius ^ η) + 2 * scale * radius ^ (β - 1))) →
    let gridSize := t * ((0 + 1) * ((m₀*s₀ + 2)*d)) + 1
    let images₀ := fun (a : 𝓞 F) v (i : Node) (z : F) =>
      ∑ τ ∈ Finset.univ.filter good, τ z • sampleTensorFrob coord t (Y₁ a v i τ)
    let validBound := fun (_ : Ideal (𝓞 F)) (_ : Node) (z : F) =>
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))
    let err₀ := (2 : ℝ) ^ (-(scale * radius ^ β) + scale * radius ^ (β - 1)) +
        (2 : ℝ) ^ (-(scale * radius ^ η) + scale * radius ^ (β + γ + 2) +
          2 * scale * radius ^ (β - 1))
    ∀ (hnodes : gridSize ≤ sampledIndex S primes aux ^ exponent)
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
    (copies rankWidth repeatFactor : ℕ) (hrep : 0 < repeatFactor)
    (digits : ℕ) (entryBound : ℝ) (hentry : 1 ≤ entryBound)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ entryBound)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (modelCap : ℝ) (hmc : 1 ≤ modelCap)
    (hmce : modelCap + 2 / (2 : ℝ)^digits ≤ entryBound) (hmcd : modelCap ≤ 2^digits),
    let Terms := ↥s × Node × (F →ₐ[L] ℂ)
    let Entry := SliceSlot H m₀ N s₀
    let steps := m₀*s₀
    let ι := Fin copies × (Rep × Core)
    let Low := Fin rankWidth
    let Allowed := {a : 𝓞 F // a ∈ G ∧ a ≠ 0 ∧ bound a}
    let Paths := StationPath steps ι (ι ⊕ Low)
    let widthDim := Fintype.card (sliceData H m₀ N s₀)
    let Endpt := EndIndex steps (Fintype.card (sliceData H m₀ N s₀))
    let degree := 1 + t * (2 + 2 * steps)
    let pathCount := (Fintype.card Terms : ℝ) * (Fintype.card Paths : ℝ)^t
    let mass := pathCount * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t)) *
        (2 * (pathCount * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * entryBound^degree)))
    ∀ [Nonempty Terms]
      (blocks : Allowed → Terms → ℕ → Fin 2 → Fin copies → Matrix Core Core ℂ)
      (change : Allowed → Terms → ℕ → Fin 2 → Matrix ι ι ℂ)
      (right : Allowed → Terms → Matrix ι Endpt ℂ)
      (left : Allowed → Terms → Matrix Endpt ι ℂ)
      (hc : ∀ a k j b h i l, EntryRange digits entryBound (blocks a k j b h i l))
      (hchange : ∀ a k j b, (change a k j b).rank ≤ rankWidth)
      (hchangeNorm : ∀ a k j b i l, ‖change a k j b i l‖ ≤ modelCap)
      (hright : ∀ a k i l, EntryRange digits entryBound (right a k i l))
      (hleft : ∀ a k i l, EntryRange digits entryBound (left a k i l))
      (hmatrix : ∀ (a : Allowed) (k : Terms) (j : Entry),
        (left a k * gaugeProduct (fun i =>
          let letter := chainLetter (sliceWord H m₀ N s₀ j) i
          assignedBlocks (repeatedInput Rep (blocks a k i letter)) +
          change a k i letter) steps * right a k)
          (sliceOutput H m₀ N s₀ j) (sliceInput H m₀ N s₀ j) =
          model a.val k.1.val k.2.1 k.2.2 j.1 j.2)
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
    ∃ gridLength : ℕ, 0 < gridLength ∧ gridLength ≤ sampledIndex S primes aux ^ exponent ∧
      Nonempty (TraceData (MvPolynomial.aeval point test) (equationSpace ℂ S) Φ
        (fun _ : Option (V → Fin gridLength) => 1)
        (fun i => MvPolynomial.aeval (gridPoint anchor i) test) (gridJet k period periods test anchor) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹)

set_option maxHeartbeats 8000000 in
theorem wholeActualStationGoal_receiving {P : Type} [Field P] [CharZero P] {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {k : ℕ} (period : ℂ) (periods : Matrix V V ℂ) (anchor : V → ℤ)
    (test : MvPolynomial V ℚ) (point : V → P)
    (Φ : PowerSpace V k →L[ℂ] ℂ) (S : Set ((Fin k → Letter V) → ℤ))
    (primes : Finset ℕ) (aux exponent : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [NeZero N] [Nonempty (sliceData H m₀ N s₀)]
    (bits U M r T₀ t d : ℕ) (B₀ y m prec height : ℝ) (J : Ideal (𝓞 F))
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (fw : complexBallApproximation F)
    (hyp : WholeActualStationGoal (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
        period periods anchor test point Φ S primes aux exponent p place (primesOverFinset place (𝓞 F)) (Q484.Upper.nodeRing F) (receiveField F p place)
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift) :
    WholeReceivingGoal (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L)
        period periods anchor test point Φ S primes aux exponent p place
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift := by
  unfold WholeActualStationGoal at hyp
  unfold WholeReceivingGoal
  intro s K grid
  obtain ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,hAllPlaces,h⟩ := hyp
  refine ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,hAllPlaces,?_⟩
  intro B ε ops op poly endpoint term nodes A target Node T hm_bits q gain small budget htpos scale radius β γ η cost hscale hrad hbase hcost hbud
    model err hd0 hd1 coord sampleMatrix X Y₁ good bound valid models
  intro gridSize images₀ validBound err₀ hnodes roundBits hround hq
  exact h hm_bits (discCover_of_fw fw) q rfl (receive_places_maximal F place)
    (receive_places_ne_bot F place) (Q484.Upper.nodeRing_loc F)
    (receive_unit F p place) (receive_norm F p place) gain small budget htpos scale radius β γ η cost
    hscale hrad hbase hcost hbud model err hd0 hd1 models hnodes roundBits hround hq
    (Q484.Upper.nodeRing_frac F)

end Q484.Criterion
