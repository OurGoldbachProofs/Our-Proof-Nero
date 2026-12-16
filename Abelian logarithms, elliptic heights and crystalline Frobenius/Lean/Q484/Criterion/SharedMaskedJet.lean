import Q484.Criterion.MaskedJet
import Q484.Tensor.SharedJoint

namespace Q484.Criterion
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 8500000 in
def MaskedGoal {P : Type} [Field P] [CharZero P] {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {k : ℕ} (period : ℂ) (periods : Matrix V V ℂ) (anchor : V → ℤ)
    (test : MvPolynomial V ℚ) (point : V → P)
    (Φ : PowerSpace V k →L[ℂ] ℂ) (S : Set ((Fin k → Letter V) → ℤ))
    (primes : Finset ℕ) (aux exponent : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, Algebra F (K v)] [∀ v, NormedAlgebra ℚ_[p] (K v)]
    [NeZero N] [Nonempty (sliceData H m₀ N s₀)]
    (bits U M r T₀ t d : ℕ) (B₀ y m prec height : ℝ) (J : Ideal (𝓞 F))
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    (shift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F) : Prop :=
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

    (cover : DiscCover F) (q : ℕ) (ht : s = primesOverFinset place (𝓞 F))
    (hs : ∀ v ∈ s, v.IsMaximal) (hne : ∀ v ∈ s, v ≠ ⊥)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)

    (hunit : ∀ v : ↥s, ∀ u : 𝓞 F, u ∉ v.val → ‖(algebraMap F (K v)) (algebraMap (𝓞 F) F u)‖ = 1)
    (hnorm : ∀ v : ↥s, ‖(algebraMap F (K v)) (p : F)‖ = (p : ℝ)⁻¹)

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
    (coord : (Fin (m₀*s₀) → Bool) × sliceEndpoint H m₀ N s₀ →
      sliceEndpoint H m₀ N s₀ → Space →L[ℂ] ℂ)
    (hc₁ : ∀ i j, ‖coord i j‖ ≤ 1)
    (X Y₁ : 𝓞 F → Ideal (𝓞 F) → Node → (F →ₐ[ℚ] ℂ) → Space)
    (err : ℝ) (hd0 : 0 ≤ err) (hd1 : err ≤ 1),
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
      (∀ (τ : F →ₐ[ℚ] ℂ) i j, τ ((algebraMap (𝓞 F) F a •
        (term v).map (eval (fun u => grid v u (k u)))) i j) = coord i j (X a v k τ)) ∧
      (∀ τ ∈ Finset.univ.filter good, ‖X a v k τ - Y₁ a v k τ‖ ≤ err) ∧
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
    ∀ {Station : Type} (hnodes : gridSize ≤ sampledIndex S primes aux ^ exponent)
    (roundBits : ℕ) (hround : 0 < (roundBits : ℝ)) (hq : 0 < q)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (objective : ((ChainEntries (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t) → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt (identityPower (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t) objective diam delta)
    (stations : Finset Station) (fee usage len : Station → ℝ) (stationC stationH saving slack levelScale data ideal idealLoss : ℝ)
    (hstep : ∀ i ∈ stations, fee i ≤ usage i * stationC + len i * stationH + len i * slack)
    (hu : ∑ i ∈ stations, usage i = 1) (hlen : ∑ i ∈ stations, len i = 1 + 2 * saving)
    (hγ : 0 ≤ saving) (hdim : stationC + stationH ≤ levelScale + data + slack)
    (hgap : 1 ≤ levelScale - 2 * stationH)
    (hideal : (1 + saving) * levelScale + data - idealLoss ≤ ideal)
    (hslack : slack + (1 + 2 * saving) * slack + idealLoss ≤ saving / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : roundBits * Dhalf ≤ q) (hY : (t : ℝ) * ideal ≤ objective (identityPower (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t))
    {Systems Params Paths : Type} [Fintype Paths] [Nonempty Systems]
    (steps digits : ℕ) (entryBound : ℝ) (hentry : 1 ≤ entryBound)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ entryBound)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits),
    let Terms := ↥s × Node × (F →ₐ[L] ℂ)
    let Entry := SliceSlot H m₀ N s₀
    let Variables := Terms ⊕ Params
    let position := slicePosition H m₀ N s₀ t
    let degree := 1 + t * (2 + 2 * steps)
    let pathCount := (Fintype.card Terms : ℝ) * (Fintype.card Paths : ℝ)^t
    let mass := pathCount * (2 * (2 * (digits : ℝ) + 1))^degree
    let loss := Real.sqrt (Fintype.card (StationStreams (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t)) *
        (2 * (pathCount * ((degree : ℝ) * (2 / (2 : ℝ)^digits) * entryBound^degree)))
    ∀ [Nonempty Terms] (mask : Params → Option Bool) (left right : Terms → Entry → Paths → Params)
      (first second : Terms → Entry → Paths → Fin steps → Params),
    let entries := pathEntry left right first second
    (∀ a ∈ G, a ≠ 0 → bound a →
      (∀ v ∈ s, ∀ i (φ : F →ₐ[L] ℂ) i₁ i₂, coord i₁ i₂ (Y₁ a v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord i₁ i₂ (Y₁ a v i (φ.restrictScalars ℚ)))) ∧
      ∃ z : Params → ℂ, (∀ i b, mask i = some b → z i = if b then 1 else 0) ∧ (∀ i, ‖z i‖ + 2 / (2 : ℝ)^digits ≤ entryBound) ∧
        (∀ i, ‖z i‖ ≤ 2^digits) ∧ ∀ k j, (∑ i, z (left k j i) * z (right k j i) *
          ∏ h, z (first k j i h) * z (second k j i h)) =
          coord j.1 j.2 (Y₁ a k.1.val k.2.1 (k.2.2.restrictScalars ℚ))) →
    ∀ (hprecision : roundBits ≤ digits*degree)
    (φ : Systems → (((i : ChainSites (m₀*s₀)) → siteBasis (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t i) → ℂ) → ℝ)
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites (m₀*s₀)) → Fin n → siteBasis (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t i) → ℂ) → ℝ)
    (mult : ∀ b n periods, χ b n (sitePower n periods) = (φ b periods)^n)
    (sumSites : ∀ b, SiteSum (siteBasis (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t) (PairedIndex digits degree Terms) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t i)
      (Fin (n * k + 1)) (χ b n))
    (base : ℝ) (hdiam : 0 < diam) (hbase₀ : 0 ≤ base)
    (hover : diam * (log (Fintype.card (PairedIndex digits degree Terms)) / log 2) ≤ overhead)
    (hbaseEq : base = (t : ℝ) * ∑ i ∈ stations, fee i)
    (hP : ∀ Y, objective Y = ⨆ b, diam * (log (φ b (grouped (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t Y)) / log 2))
    (b₀ : ℝ)
    (degenerate : ∀ digitsRe digitsIm : Variables → Fin (2*digits+1) → ℤ,
      (∀ i j, (digitsRe i j).natAbs < 2 ∧ (digitsIm i j).natAbs < 2) →
      (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
        radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i)) y
          (MvPolynomial.X (Sum.inr i)) = if b then 1 else 0) →
      ∃ p : PairedIndex digits degree Terms → Entry → Polynomial ℂ, ∃ e : PairedIndex digits degree Terms → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*digits*degree+1) × Terms, ∀ j, (p (.inl k) j).eval 0 =
      radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*digits*degree+1) × Terms, ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval digits (fun i => gaussianDigit digits (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (position ((groupLegs (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t).symm j) i)).eval z)) /
        log 2) ≤ base))
    (htail : loss + Real.sqrt (Fintype.card (StationStreams (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t)) *
      (2 * mass / (2 : ℝ)^roundBits) ≤ b₀)
    (herr : Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * (t * ε * (1 + ε) ^ t) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H m₀ N s₀ t)) * B ^ t) + (∑ _v ∈ s, ∑ _i : V → Fin gridSize, err₀) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size₁ : 0 ≤ objective (identityPower (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t) + diam * (Real.log (Fintype.card (ChainEntries (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t)) / Real.log 2))
    (smallness : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (objective (identityPower (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t) + diam * (Real.log (Fintype.card (ChainEntries (m₀*s₀) (Fintype.card (sliceData H m₀ N s₀)) t)) / Real.log 2)) ≤ 1)
    (savingBudget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (t : ℝ) * saving / 2),
    ∃ gridLength : ℕ, 0 < gridLength ∧ gridLength ≤ sampledIndex S primes aux ^ exponent ∧
      Nonempty (TraceData (MvPolynomial.aeval point test) (equationSpace ℂ S) Φ
        (fun _ : Option (V → Fin gridLength) => 1)
        (fun i => MvPolynomial.aeval (gridPoint anchor i) test) (gridJet k period periods test anchor) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹)

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
theorem sharedMaskedJet {P : Type} [Field P] [CharZero P] {F I V : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {k : ℕ} (period : ℂ) (periods : Matrix V V ℂ) (anchor : V → ℤ)
    (test : MvPolynomial V ℚ) (point : V → P) (hzero : aeval point test = 0)
    (Φ : PowerSpace V k →L[ℂ] ℂ) (S : Set ((Fin k → Letter V) → ℤ))
    (primes : Finset ℕ) (aux exponent : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hplace : place ≠ ⊥)
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, Algebra F (K v)] [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (hσ : ∀ v, DenseRange (algebraMap F (K v)))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖algebraMap F (K v) a‖ ≤ 1 → a ∈ R v.val)

    [NeZero N] {Y Y₀ : Fin m₀ → Type}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (Y₀ j)] [∀ j, DecidableEq (Y₀ j)]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1) (bits : ℕ)
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ Y₀ j)
    (A₀ : ∀ j, Matrix (Y j) (Y₀ j) ℂ) (D : ∀ j, Matrix (Y₀ j) (Y j) ℂ)
    {b : Fin m₀ → ℝ}
    (hda : ∀ j, D j * A₀ j = 1) (had : ∀ j, A₀ j * D j = 1)
    (ha : ∀ j i k, ‖A₀ j i k‖ ≤ b j) (hd' : ∀ j i k, ‖D j i k‖ ≤ b j)
    (y : ℝ) (E : Fin (m₀*s₀) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m₀*s₀) × Bool → ℤ → Matrix I I F)
    {δ B₀ ρ : ℝ} {U M P₀ r T₀ : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ((distinguishedLift e (piMatrix (waveTerm f A₀ D t u)) - E t u).rank : ℝ) ≤ ρ)
    (he₀ : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ₀ (Z t u i j)‖ ≤ δ)
    (hM : (∏ j, ((N : ℝ) * b j)) ≤ 2^M)
    (hsmall : ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B₀) ≤ 1 / 2^(P₀+1))
    (hsize : ((waveIndices y).card : ℝ) * (δ + B₀) ≤ 2^T₀)
    (hrank : ∀ t : Fin (m₀*s₀) × Bool,
      H * ((8 * (1/y) * N + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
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
    [Nonempty I] {Letters : Type} [Fintype Letters] [DecidableEq Letters]
    (localHeight prec disc : ℝ) (hprec : 0 ≤ prec)
    (localWeight : ↥s → ℝ) (hleWeight : ∀ v, localWeight v ≤ 1)
    (prime : ↥s → HeightOneSpectrum (𝓞 F))
    (compatible : ∀ v (archExp : F), ‖algebraMap F (K v) archExp‖ ≤ 1 → (prime v).valuation F archExp ≤ 1)
    (permutation : Ideal (𝓞 F) → Equiv.Perm I)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I (MvPolynomial V F))
    {block c : ℕ} (idx : I ≃ Fin block × Letters) (correctionMatrix : Matrix (Fin c) (Fin block) F)
    (hdegRaw : ∀ (u : waveDomain m₀ s₀ y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ d)
    (rawBits : ℕ) (finExp : FinitePlace F → ℝ) (archExp : InfinitePlace F → ℝ)
    (rawNorm rowNorm boundExp Hbudget : ℝ) (hrawNorm : 0 ≤ rawNorm) (hboundExp : 0 ≤ boundExp)
    (hcst : 1 + c * (rawNorm * (rowNorm + 1)) ≤ (2 : ℝ) ^ boundExp)
    (hb : ∀ localWeight, 0 ≤ finExp localWeight) (ha' : ∀ localWeight, 0 ≤ archExp localWeight)
    (hbudget₀ : ∀ r, coefficientCost r finExp archExp ≤ Hbudget)
    (hfin : ∀ (l : FinitePlace F) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      l ((((raw u.1.1 u.1.2).map (fun q => q.coeff d)) * reindexedCorrection idx correctionMatrix : Matrix I I F) i j) ≤
        max (l ((2 : F) ^ rawBits))⁻¹ ((2 : ℝ) ^ finExp l * (l ((block.factorial : F) ^ c))⁻¹))
    (hinf : ∀ (l : InfinitePlace F) (u : waveDomain m₀ s₀ y) i j (d : V →₀ ℕ),
      ‖l.embedding ((((raw u.1.1 u.1.2).map (fun q => q.coeff d)) * reindexedCorrection idx correctionMatrix : Matrix I I F) i j)‖ ≤
        (2 : ℝ) ^ archExp l + c * (rawNorm * ((2 : ℝ) ^ archExp l * rowNorm + 1)))
    (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v)) (x : ∀ v, V → K v)
    (m : ℝ) (hm : 0 ≤ m) (hcompare : (2 : ℝ) ^ (-40 * prec) ≤ ((2 : ℝ)^m)) (hH : 0 ≤ localHeight) (hlocalSize : ((2 : ℝ)^m) ≤ (2 : ℝ) ^ localHeight) 
    (hz0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(algebraMap F (K v)) (Z u.1.1 u.1.2 i j)‖ ≤ ((2 : ℝ)^m))
    (ht0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖(original v u - ((waveShear (permutation v.val) (raw u.1.1 u.1.2)).map (MvPolynomial.map (algebraMap F (K v)))).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * prec))
    (ho0 : ∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ)^m)
    (rowBound : ℝ) (hr0 : 0 ≤ rowBound) (hR0 : (2 : ℝ)^m * max 1 rowBound ≤ (2 : ℝ)^localHeight)
    (hU0 : ∀ v i j, ‖(algebraMap F (K v)) (correctionMatrix i j)‖ ≤ rowBound)
    (fw : ∀ (v : ↥s) (z : K v), ‖z‖ ≤ 1 → ∀ rowBound : ℝ,
      disc ≤ rowBound + localWeight v * (-Real.log ((p : ℝ) ^ (2 * ⌈localHeight / (Real.log p / Real.log 2)⌉₊ + ⌈40 * prec / (Real.log p / Real.log 2)⌉₊ + 1 : ℕ))) →
      ∃ archExp : F, (∀ l : HeightOneSpectrum (𝓞 F), l ≠ prime v → l.valuation F archExp ≤ 1) ∧
        ‖(algebraMap F (K v)) archExp - z‖ ≤ ‖(p : K v) ^ (2 * ⌈localHeight / (Real.log p / Real.log 2)⌉₊ + ⌈40 * prec / (Real.log p / Real.log 2)⌉₊ + 1 : ℕ)‖ ∧ ∀ τ : F →+* ℂ, ‖τ archExp‖ ≤ Real.exp rowBound) :
    let shift := fun v i z => waveShear (permutation v) (raw i z)
    let corr := fun v (_ : Fin (m₀*s₀) × Bool) (_ : ℤ) => waveShear (permutation v) (reindexedCorrection idx correctionMatrix)
    let sample := fun (v : ↥s) (u : waveDomain m₀ s₀ y) => (shift v.val u.1.1 u.1.2).map (MvPolynomial.map ((algebraMap F (K v))))
    let logPrime := Real.log p / Real.log 2
    let valBound : ℕ := ⌈localHeight / logPrime⌉₊
    let modOrder : ℕ := 2 * valBound + ⌈40 * prec / logPrime⌉₊ + 1
    let height : ℝ := ((rawBits + Hbudget + Real.log ((block.factorial : ℝ) ^ c) / Real.log 2 + boundExp) * Real.log 2 + (2 * (valBound : ℝ) * Real.log p + Real.log (max 1
          ((Fintype.card I : ℝ) * (Real.exp disc * (p : ℝ) ^ modOrder / (p : ℝ) ^ valBound) ^ 2))) +
          Real.log 2)
    ∃ lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F,
      MaskedGoal (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (Space := Space) (L := L)
        period periods anchor test point Φ S primes aux exponent p place s R K
        bits U M r T₀ t d B₀ y m prec height J Z shift corr lift := by
  intro shift corr sample logPrime valBound modOrder
    height
  obtain ⟨lift,hshift,hdeg,hcoeff⟩ := sharedJoint (D := Letters) (m₀ := m₀) (s₀ := s₀) (V := V) y s K ultra p localHeight prec disc
    localWeight hleWeight prime compatible Z permutation raw idx correctionMatrix d hdegRaw rawBits
    finExp archExp rawNorm rowNorm boundExp Hbudget hrawNorm hboundExp hcst hb ha'
    hbudget₀ hfin hinf original x m hcompare hH hlocalSize hz0 ht0 ho0 rowBound hr0 hR0 hU0 fw
  refine ⟨lift, ?_⟩
  unfold MaskedGoal
  intro grid
  obtain ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,h⟩ :=
    maskedJet (Space := Space) (L := L) period periods anchor test point hzero Φ S primes aux exponent
      p place hplace s R K (fun v => algebraMap F (K v)) hσ ultra hr σ₀ imag himag bits
      e f A₀ D hda had ha hd' y E Z hE he₀ hM hsmall hsize hrank hrd hbits₀ hd hn
      hu₀ hm₀ hp hx hx' J hJ hden₀ hB hall t d shift corr lift
  refine ⟨u,w,c₀,out,input,G,hG,hlog,hcR,hu,hw,hc,ho,hi,?_⟩
  intro B ε ops op poly endpoint term nodes A target Node T
    hm_bits cover q ht hs hne loc hunit hnorm gain small budget htpos
  exact h x m prec hm hprec hm_bits hshift hdeg cover q ht hs hne loc hunit hnorm
    gain small budget htpos height hcoeff

end Q484.Criterion

