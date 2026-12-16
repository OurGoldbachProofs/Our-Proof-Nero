import Q484.Quant.ActualNetworkDisc
import Q484.Quant.LocalStationRead

namespace Q484.Quant
open Q484.Smooth Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/- The grid size, true evaluation, stopped section and sampled index in
selected_grid_jets are fixed here before any trace witnesses are used. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
theorem actualStationDiscJetTrace {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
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
    (embed : ∀ v, F →+* Kv v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ point y : Kv v, ‖point + y‖ ≤ max ‖point‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖embed v a‖ ≤ 1 → a ∈ R v.val)
    (deg : ℕ)
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F)
    (term : Ideal (RingOfIntegers F) →
      Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
        (sliceEndpoint height rows sizeN window) (MvPolynomial ι F))
    (point : ∀ v, ι → Kv v)
    (grid : Ideal (RingOfIntegers F) → ι → Fin (copies * ((0 + 1) * deg) + 1) → F)
    (hinj : ∀ v : ↥places, ∀ a, Function.Injective (fun i => embed v (grid v.val a i)))
    (major accuracy : ℝ) (hB : 1 ≤ major)
    (hdeg : ∀ v i j, (MvPolynomial.map (embed v) (term v.val i j)).totalDegree ≤ deg)
    (hend : ∀ v i j, localPair major ((2 : ℝ) ^ (-30 * accuracy) * major)
      (embed v (endpoint i j)) (MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (term v.val i j))))
    (ξ : F)
    (charge : ↥places → ℝ) (hcost : ∀ v, ‖embed v ξ‖ * (major * (major) ^ copies)
      ≤ (2 : ℝ) ^ charge v) (hcharge : ∀ v, charge v + q ≤ 30 * accuracy)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (hnodes : (copies * ((0 + 1) * deg) + 1) ≤ sampledIndex S primes aux ^ D)
    (hs : ∀ v ∈ places, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ places →
      ∀ j, localMultiple (2 ^ q) (R m : Set F) (ξ * (stationTensor copies endpoint) j))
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
    {Systems σ I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty Systems]
    {G : Type} [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
    (imag : G) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) G)] (r : ℕ)
    [hne : Nonempty (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ))]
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
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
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
    (mask : σ → Option Bool) (i₀ i₁ : σ) (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (blocks : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → (Fin (rows*window) → Fin 2) → ℕ → Matrix I I σ)
    (rowFactor : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → (Fin (rows*window) → Fin 2) → ℕ → Matrix I J σ)
    (colFactor : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → (Fin (rows*window) → Fin 2) → ℕ → Matrix J I σ)
    (rightEnd : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → Matrix I (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) σ)
    (leftEnd : (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) → Matrix (EndIndex (rows*window) (Fintype.card (sliceData height rows sizeN window))) I σ)
    (assign : σ → ℂ) (hmask : ∀ i b, mask i = some b → assign i = if b then 1 else 0)
    (hassign : ∀ i, ‖assign i‖ + 2 / (2 : ℝ)^r ≤ entryBound) (hrange : ∀ i, ‖assign i‖ ≤ 2^r)
    (heval : ∀ k (j : SliceSlot height rows sizeN window), ((leftEnd k).map assign * gaugeProduct (fun i =>
        (blocks k (sliceWord height rows sizeN window j) i).map assign + (rowFactor k (sliceWord height rows sizeN window j) i).map assign *
        (colFactor k (sliceWord height rows sizeN window j) i).map assign) (rows*window) * (rightEnd k).map assign)
        (sliceOutput height rows sizeN window j) (sliceInput height rows sizeN window j) =
        coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (upper : ∀ b k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      φ b (chainOutput (fun u i => (blocks k u i).map w + (rowFactor k u i).map w * (colFactor k u i).map w)
        ((rightEnd k).map w) ((leftEnd k).map w)) ≤ exp (base * log 2 / diam))
    (htail : (Real.sqrt (Fintype.card (StationStreams (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) *
      (2 * (((Fintype.card (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) : ℝ) * (Fintype.card (StationPath (rows * window) I (I ⊕ J)) : ℝ)^copies) * (((1 + copies * (2 + 2*(rows * window))) : ℝ) * (2 / (2 : ℝ)^r) * entryBound^(1 + copies * (2 + 2*(rows * window))))))) + Real.sqrt (Fintype.card (StationStreams (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) *
      (2 * (((Fintype.card (↥places × (ι → Fin (copies * ((0 + 1) * deg) + 1)) × (F →ₐ[G] ℂ)) : ℝ) * (Fintype.card (StationPath (rows * window) I (I ⊕ J)) : ℝ)^copies) * (2 * (2 * (r : ℝ) + 1))^(1 + copies * (2 + 2*(rows * window)))) / (2 : ℝ)^m) ≤ b₀)
    (herr : a₀ + (∑ _v ∈ places, ∑ _i : ι → Fin (copies * ((0 + 1) * deg) + 1), discTraceError accuracy radius B₁ C₁ D₁) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ (copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      ((copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries (rows * window) (Fintype.card (sliceData height rows sizeN window)) copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2) :
    ∃ N : ℕ, 0 < N ∧ N ≤ sampledIndex S primes aux ^ D ∧
      ∃ t : TraceData (MvPolynomial.aeval x f) (equationSpace ℂ S) Φ
        (fun _ : Option (ι → Fin N) => 1)
        (fun i => MvPolynomial.aeval (gridPoint a i) f) (gridJet k τ U f a) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹, TraceCongruences t := by
  let T := fun v (i : ι → Fin (copies * ((0+1)*deg) + 1)) =>
    stationTensor copies ((term v).map (MvPolynomial.eval (fun l => grid v l (i l))))
  let bound := fun v : ↥places => 1 + ∑ i, ∑ j, ‖embed v (T v.val i j)‖
  have hsize : ∀ v i j, ‖embed v (T v.val i j)‖ ≤ bound v := by
    intro v i j
    calc
      _ ≤ ∑ l, ‖embed v (T v.val i l)‖ :=
        Finset.single_le_sum (f := fun l => ‖embed v (T v.val i l)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ a, ∑ l, ‖embed v (T v.val a l)‖ :=
        Finset.single_le_sum (f := fun a => ∑ l, ‖embed v (T v.val a l)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have h := fun v => station_matrix_inputs (t := copies) (embed v) (point v) endpoint
    (term v.val) (hdeg v) (hend v)
  refine actualDiscJetTrace (σ := σ) (I := I) (J := J) τ U a f x Φ S primes aux D
    height rows sizeN window copies hd m q hm hq R frac places Kv embed hdense ultra hr
    deg 0 (fun _ => []) (fun v => (stationMatrix (term v.val)).map (MvPolynomial.map (embed v)))
    (fun _ => rfl) (fun _ _ hm' => by simp at hm') (fun v => (h v).1) point
    (fun v l j => embed v (grid v.val l j)) hinj (fun _ => [])
    (fun v => (stationMatrix endpoint).map (embed v)) (fun _ => major) accuracy
    (fun _ => hB) (fun _ => .nil) (fun v => (h v).2.1) (stationTensor copies endpoint) T
    ?_ ?_ ξ bound (fun _ => by unfold bound; positivity) hsize charge ?_ hcharge hnorm hnodes
    hs loc hξ P diam delta cmp s cost u len C H γ ε scale data ideal δ hstep hu hlen hγ
    hdim hgap hideal hslack overhead tol Dhalf hD hq' hY imag himag r hprecision φ χ mult
    sumSites powSites base hdiam hbase ho hbaseEq hP radius B₁ C₁ D₁ hacc hrad hdegree
    cover hdisc coord (fun _ _ => hc _ _) X Y ?_ gap hg0 hg1 he bad discBudget a₀ b₀ ha hy
    entryBound hentry hw₀ hw' hφ mask i₀ i₁ h₀ h₁ blocks rowFactor colFactor rightEnd
    leftEnd assign hmask hassign hrange heval upper htail herr htol hsmall size small budget
  · intro v ij
    rw [List.prod_nil, Matrix.one_mul]
    exact (h v).2.2.1 ij
  · intro v i ij
    rw [List.prod_nil, Matrix.one_mul]
    exact (h v).2.2.2 (fun l => grid v.val l (i l)) ij
  · simpa only [Nat.zero_add, pow_one] using hcost
  · intro v hv i ψ r' c'
    exact station_matrix_site _ ψ coord (X v i ψ) (site v hv i ψ) r' c'

end Q484.Quant


