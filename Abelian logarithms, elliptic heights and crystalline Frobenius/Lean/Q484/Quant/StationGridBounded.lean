import Q484.Quant.DiscEntryRange
import Q484.Quant.LocalStationGrid
import Q484.Criterion.LabelledChain
import Q484.Criterion.PhysicalChain

namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open Q484.Local
open scoped Classical NumberField

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/- The grid size, true evaluation, stopped section and sampled index in
selected_grid_jets are fixed here before any trace witnesses are used. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
def StationBoundedConditions {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (S : Set ((Fin k → Letter ι) → ℤ))
    (primes : Finset ℕ) (aux D : ℕ)
    {F A : Type} [Field F] [NumberField F]
    (height rows sizeN window copies : ℕ)
    (m q : ℕ) (R : Ideal (RingOfIntegers F) → Subring F)
    (places : Finset (Ideal (RingOfIntegers F)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] [∀ v, CharZero (Kv v)]
    (emb : ∀ v, F →+* Kv v) (major accuracy : ℝ)
    (deg : ℕ)
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F)
    (term : Ideal (RingOfIntegers F) →
      Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
        (sliceEndpoint height rows sizeN window) (MvPolynomial ι F))
    {Systems I J : Type} {groups ρ : ℕ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty Systems]
    {G : Type} [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
    [DecidablePred (pairedProlongation (F := F) G)]
    [hne : Nonempty (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ))]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    : Prop :=
      ∀ (grid : Ideal (RingOfIntegers F) → ι → Fin (copies * ((0 + 1) * deg) + 1) → F)
    (hinj : ∀ v : ↥places, ∀ a, Function.Injective (fun i => emb v (grid v.val a i)))
    (ξ : F)
    (charge : ↥places → ℝ) (hcost : ∀ v, ‖emb v ξ‖ * (major * (major) ^ copies)
      ≤ (2 : ℝ) ^ charge v) (hcharge : ∀ v, charge v + q ≤ 30 * accuracy)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖emb v ((2 : F) ^ q)‖)
    (hnodes : (copies * ((0 + 1) * deg) + 1) ≤ sampledIndex S primes aux ^ D)
    (hs : ∀ v ∈ places, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ places →
      ∃ b : RingOfIntegers F, b ∉ m ∧ algebraMap (RingOfIntegers F) F b * ξ ∈
        shiftIdeal q (stationTensor copies endpoint))
    (P : ((ChainEntries (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt (identityPower (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : P (identityPower (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) = (copies : ℝ) * ideal)
    (imag : G) (himag : imag ^ 2 = -1)
    (r : ℕ)
    (hprecision : m ≤ r*(1 + copies * (2 + 2*(rows * window))))
    (φ : Systems → (((i : ChainSites (rows * window)) → siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies i) → ℂ) → ℝ)
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites (rows * window)) → Fin n → siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum (siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) (PairedIndex r (1 + copies * (2 + 2*(rows * window))) (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ))) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies i)
      (Fin (n * k + 1)) (χ b n))
    (base : ℝ) (hdiam : 0 < diam) (hbase : 0 ≤ base)
    (ho : diam * (log (Fintype.card (PairedIndex r (1 + copies * (2 + 2*(rows * window))) (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)))) / log 2) ≤ overhead)
    (hbaseEq : base = (copies : ℝ) * ∑ i ∈ s, cost i)
    (hP : ∀ Y, P Y = ⨆ b, diam * (log (φ b (grouped (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies Y)) / log 2))
    (radius B₁ C₁ D₁ : ℝ) (hacc : 0 < accuracy) (hrad : 2 ≤ radius)
    (hdegree : radius ^ (-C₁) * (Module.finrank ℚ G : ℝ) < 2)
    (cover : DiscCover F)
    (hdisc : ∀ v ∈ places, ∀ i : ι → Fin (copies * ((0+1)*deg) + 1), ∀ ht : ∃ j, (stationTensor copies ((term v).map (MvPolynomial.eval (fun l => grid v l (i l))))) j ≠ 0,
      discCost (shiftFraction q ((stationTensor copies ((term v).map (MvPolynomial.eval (fun l => grid v l (i l)))))) ht) ≤ accuracy * radius ^ (B₁ - 1))
    (coord : (sliceWords rows window × sliceEndpoint height rows sizeN window) →
      sliceEndpoint height rows sizeN window → Z →L[ℂ] ℂ)
    (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((0 + 1) * deg) + 1)) →
      (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ v ∈ places, ∀ i, ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (MvPolynomial.eval (fun l => grid v l (i l)) (term v r c)) = coord r c (X v i σ))
    (gap : ℝ) (hg0 : 0 ≤ gap) (hg1 : gap ≤ 1)
    (he : ∀ v ∈ places, ∀ i, ∀ j ∈ Finset.univ.filter (pairedProlongation (F := F) G), ‖X v i j - Y v i j‖ ≤ gap)
    (bad : ∀ v ∈ places, ∀ i, (∑ j ∈ Finset.univ.filter (fun j => ¬ (pairedProlongation (F := F) G) j),
      Real.sqrt (Fintype.card (StationStreams (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) * ‖X v i j‖ ^ copies) ≤
      (2 : ℝ) ^ (accuracy * radius ^ (B₁ - 1)))
    (discBudget : ∀ v ∈ places, ∀ i, (∑ j ∈ Finset.univ.filter (pairedProlongation (F := F) G),
      Real.sqrt (Fintype.card (StationStreams (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) *
        (copies * gap * (‖X v i j‖ + 1) ^ copies)) ≤
      (2 : ℝ) ^ (-(accuracy * radius ^ D₁) + 2 * accuracy * radius ^ (B₁ - 1)))
    (a₀ b₀ : ℝ) (ha : ‖traceVector (identityPower (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies ∘ streamEntries (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies) - rawVector ξ (stationTensor copies endpoint)‖ ≤ a₀)
    (hy : ∀ v ∈ places, ∀ i (ψ : F →ₐ[G] ℂ) a b,
      coord a b (Y v i (conjEmbedding (ψ.restrictScalars ℚ))) =
        star (coord a b (Y v i (ψ.restrictScalars ℚ))))
    (entryBound : ℝ) (hentry : 1 ≤ entryBound)
    (hw₀ : (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)) + 2 / (2 : ℝ)^r ≤ entryBound)
    (hw' : (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)) ≤ 2^r)
    (hφ : ∀ b W, 0 ≤ φ b W)
    (c : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → ℕ → Fin 2 → Fin groups → Matrix J J ℂ)
    (matrixCorrection : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → ℕ → Fin 2 → Matrix (Fin groups × (I × J)) (Fin groups × (I × J)) ℂ)
    (right : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → Matrix (Fin groups × (I × J)) (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) ℂ)
    (left : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → Matrix (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) (Fin groups × (I × J)) ℂ)
    (hcNorm : ∀ k j b h i l, ‖c k j b h i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hRank : ∀ k j b, (matrixCorrection k j b).rank ≤ ρ)
    (hCorrection : ∀ k j b i l, ‖matrixCorrection k j b i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hrightNorm : ∀ k i l, ‖right k i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hleftNorm : ∀ k i l, ‖left k i l‖ ≤ (2 : ℝ)^(accuracy * radius^(B₁ + C₁ + 2)))
    (hchain : ∀ k (j : SliceSlot height rows sizeN window),
      (left k * gaugeProduct (fun i => assignedBlocks (repeatedInput I
        (c k i (chainLetter (sliceWord height rows sizeN window j) i))) +
        matrixCorrection k i (chainLetter (sliceWord height rows sizeN window j) i))
        (rows*window) * right k) (sliceOutput height rows sizeN window j) (sliceInput height rows sizeN window j) =
        coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (repeatCount : ℕ) (hrep : 0 < repeatCount)
    (ψ : Systems → ∀ n : ℕ, ((∀ i, Fin (n * (copies*(rows*window)*((repeatCount-1)^2)) + 1) × (Fin n → siteBasis (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies i)) → ℂ) → ℝ)
    (mono : ∀ b n (W : ∀ i, Matrix (Fin n → siteBasis (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies i)
      (Fin (n * (copies*(rows*window)*((repeatCount-1)^2)) + 1) × (Fin n → siteBasis (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies i)) ℂ) V, χ b n (contractSites W V) ≤ ψ b n V)
    (add : ∀ b n U, ψ b n (blockTensor U) = ∑ j, χ b n (U j))
    (nonneg : ∀ b n T, 0 ≤ χ b n T)
    (scalar : ∀ b n (c : ℂ) T, χ b n (c • T) ≤ χ b n T)
    (bound : ∀ b (U : (Fin (rows*window) → Fin 2) → ℕ →
        Matrix (Fin (packingBound groups repeatCount (rows*window)) × J) (Fin (packingBound groups repeatCount (rows*window)) × J) ℂ)
      (D : (Fin (rows*window) → Fin 2) → ℕ → Matrix (gaugeRepeatState I J groups repeatCount (rows*window)) (gaugeRepeatState I J groups repeatCount (rows*window)) ℂ)
      (right' : Matrix (gaugeRepeatState I J groups repeatCount (rows*window)) (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) ℂ)
      (left' : Matrix (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) (gaugeRepeatState I J groups repeatCount (rows*window)) ℂ),
      (∀ (i : Fin (rows*window)) (w w' : Fin (rows*window) → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin (rows*window)), (D w i.val).rank ≤ ρ) →
      φ b (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin repeatCount × I) (Fin repeatCount × I) ℂ)
        (U w j) + D w j) right' left') ≤ exp (base * log 2 / diam))
    (htail : (Real.sqrt (Fintype.card (StationStreams (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) *
      (2 * (((Fintype.card (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) : ℝ) * (Fintype.card (StationPath (rows * window) (Fin groups × (I × J)) ((Fin groups × (I × J)) ⊕ Fin ρ)) : ℝ)^copies) * (((1 + copies * (2 + 2*(rows * window))) : ℝ) * (2 / (2 : ℝ)^r) * entryBound^(1 + copies * (2 + 2*(rows * window))))))) + Real.sqrt (Fintype.card (StationStreams (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) *
      (2 * (((Fintype.card (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) : ℝ) * (Fintype.card (StationPath (rows * window) (Fin groups × (I × J)) ((Fin groups × (I × J)) ⊕ Fin ρ)) : ℝ)^copies) * (2 * (2 * (r : ℝ) + 1))^(1 + copies * (2 + 2*(rows * window)))) / (2 : ℝ)^m) ≤ b₀)
    (herr : a₀ + (∑ _v ∈ places, ∑ _i : ι → Fin (copies * ((0 + 1) * deg) + 1), discTraceError accuracy radius B₁ C₁ D₁) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ (copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      ((copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2),
    ∃ N : ℕ, 0 < N ∧ N ≤ sampledIndex S primes aux ^ D ∧
      ∃ t : TraceData (MvPolynomial.aeval x f) (equationSpace ℂ S) Φ
        (fun _ : Option (ι → Fin N) => 1)
        (fun i => MvPolynomial.aeval (gridPoint a i) f) (gridJet k τ U f a) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹, TraceCongruences t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
theorem stationGridBoundedJetTrace {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (S : Set ((Fin k → Letter ι) → ℤ))
    (primes : Finset ℕ) (aux D : ℕ)
    {F A : Type} [Field F] [NumberField F]
    (height rows sizeN window copies : ℕ)
    (hd : 0 < (Fintype.card (sliceData height rows sizeN window)))
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (places : Finset (Ideal (RingOfIntegers F)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] [∀ v, CharZero (Kv v)]
    [∀ v, Algebra F (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
    (hdense : ∀ v, DenseRange (algebraMap F (Kv v)))
    (ultra : ∀ v, ∀ point y : Kv v, ‖point + y‖ ≤ max ‖point‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖algebraMap F (Kv v) a‖ ≤ 1 → a ∈ R v.val)
    (point : ∀ v, ι → Kv v)
    {State : Type} [Fintype State] [DecidableEq State] (y : ℝ)
    (p : ℕ) (waveH accuracy : ℝ)
    (source : (Fin (rows*window) × Bool) → ℤ → Matrix State State F)
    (perm : Ideal (𝓞 F) → Equiv.Perm State) (block rawBits waveRows d : ℕ)
    {Systems I J : Type} {groups ρ : ℕ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty Systems]
    {G : Type} [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
    [DecidablePred (pairedProlongation (F := F) G)]
    [hne : Nonempty (↥places × (ι → Fin (copies * ((0 + 1) * ((rows*window+2)*d)) + 1)) × (F →ₐ[G] ℂ))]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (waveA Hbudget : ℝ) (original : ∀ v, waveDomain rows window y → Matrix State State (Kv v))
    (mass : ℝ) (hmass : 0 ≤ mass) (hmassSmall : mass ≤ 10 * accuracy)
    (correctionCost : Matrix State State F → Prop)
    (raw : (Fin (rows*window) × Bool) → ℤ → Matrix State State (MvPolynomial ι F))
    (hg : gridWaveConclusion y places Kv p waveH accuracy source perm block rawBits waveRows d waveA Hbudget
      original point mass correctionCost raw)
    (bits : ℕ) (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F) (offset : Fin (rows*window) × Bool → Matrix State State F)
    (out : Matrix (sliceEndpoint height rows sizeN window) State F) (input : Matrix State (sliceEndpoint height rows sizeN window) F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hoff : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (offset t i j))
    (hout : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hindex : ∀ t k, k ∈ waveIndices y → |index t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) :
    let emb := fun v => algebraMap F (Kv v)
    let shift := fun v t z => waveShear (perm v) (raw t z)
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • source t (index t k)) + offset
    let endpoint := sliceMatrix ops word out input
    let major := ((2 : ℝ) ^ (2*mass)) ^ (rows*window + 2)
    (∀ v, (‖emb v (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^mass) →
    (∀ v (r : waveDomain rows window y) i j, ‖emb v (source r.1.1 r.1.2 i j)‖ ≤ (2 : ℝ)^mass) →
    (∀ v (r : waveDomain rows window y) i j, ‖(original v r -
      ((shift v.val r.1.1 r.1.2).map (MvPolynomial.map (emb v))).map (MvPolynomial.eval (point v))) i j‖ ≤
        (2 : ℝ)^(-40*accuracy)) →
    (∀ v (r : waveDomain rows window y) i j, ‖original v r i j‖ ≤ (2 : ℝ)^mass) →
    ∃ correction : Matrix State State F, correctionCost correction ∧
    ∃ lift : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix State State F,
      let op : Ideal (𝓞 F) → Fin (rows*window) × Bool → ℤ → Matrix State State (MvPolynomial ι F) :=
        fun v t z => shift v t z * (waveShear (perm v) correction).map MvPolynomial.C + (lift v t z).map MvPolynomial.C
      let poly := fun v t =>
        (∑ k ∈ waveIndices y, (MvPolynomial.C (w t k) : MvPolynomial ι F) • op v t (index t k)) + (offset t).map MvPolynomial.C
      let term := fun v => sliceMatrix (poly v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
      let deg := (rows*window+2)*d
      StationBoundedConditions (A := A) (G := G) (Z := Z) (Systems := Systems)
        (I := I) (J := J) (groups := groups) (ρ := ρ) τ U a f x Φ S primes aux D
        height rows sizeN window copies m q R places Kv emb major accuracy deg endpoint term := by
  intro emb shift ops endpoint major hbits hz ht horig
  obtain ⟨correction, hcorr, lift, hdeg, hend⟩ :=
    selected_station_endpoints y places Kv ultra p waveH accuracy source perm
      block rawBits waveRows d waveA Hbudget original point mass hmass hmassSmall
      correctionCost raw hg bits index w offset out input hw hoff hout hi hindex hbits hz ht horig
  refine ⟨correction, hcorr, lift, ?_⟩
  intro op poly term deg
  unfold StationBoundedConditions
  intro grid hinj ξ charge hcost hcharge hnorm hnodes hs loc hξ P diam delta cmp s cost u len C H γ ε scale data ideal δ
    hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY
    imag himag r
    hprecision φ χ mult sumSites powSites base hdiam hbase ho hbaseEq hP radius B₁ C₁ D₁
    hacc hrad hdegree cover hdisc coord hc X Y site gap hg0 hg1 he bad discBudget a₀ b₀ ha hy
    entryBound hentry hw₀ hw' hφ c matrixCorrection right left hcNorm hRank hCorrection hrightNorm hleftNorm hchain
    repeatCount hrep ψ mono add nonneg scalar bound htail herr htol hsmall size small budget
  have hb : 1 ≤ major := one_le_pow₀ (Real.one_le_rpow (by norm_num) (by positivity))
  exact actualStationBoundedJetTrace (G := G) (Z := Z) (Systems := Systems) (groups := groups) (ρ := ρ) (F := F) (A := A) (I := I) (J := J) τ U a f x Φ S primes aux D
    height rows sizeN window copies hd m q hm hq R frac places Kv emb hdense ultra hr
    deg endpoint term point grid hinj major accuracy hb hdeg hend ξ charge hcost hcharge hnorm hnodes hs loc hξ P diam delta cmp s cost u len C H γ ε scale data ideal δ
    hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY imag himag r
    hprecision φ χ mult sumSites powSites base hdiam hbase ho hbaseEq hP radius B₁ C₁ D₁
    hacc hrad hdegree cover hdisc coord hc X Y site gap hg0 hg1 he bad discBudget a₀ b₀ ha hy
    entryBound hentry hw₀ hw' hφ c matrixCorrection right left hcNorm hRank hCorrection hrightNorm hleftNorm hchain
    repeatCount hrep ψ mono add nonneg scalar bound htail herr htol hsmall size small budget

end Q484.Quant
