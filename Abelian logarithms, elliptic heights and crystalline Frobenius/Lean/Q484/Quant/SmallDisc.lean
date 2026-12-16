import Q484.Quant.SmallGrid
import Q484.Criterion.DiscSampleBound

namespace Q484.Quant
open Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open scoped Classical

noncomputable def discTraceError (p r b c d : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(p * r ^ b) + p * r ^ (b - 1)) +
  (2 : ℝ) ^ (-(p * r ^ d) + p * r ^ (b + c + 2) + 2 * p * r ^ (b - 1))

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/- The grid size, true evaluation, stopped section and sampled index in
selected_grid_jets are fixed here before any trace witnesses are used. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem smallDiscJetTrace {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (S : Set ((Fin k → Letter ι) → ℤ))
    (primes : Finset ℕ) (aux D : ℕ)
    {F A : Type} [Field F] [NumberField F]
    (bits width copies : ℕ) (hd : 0 < width)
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
    (deg depth : ℕ) (layers : ∀ v, List (Matrix (Fin 3 → Fin bits → Fin 2) (Fin 3 → Fin bits → Fin 2) (MvPolynomial ι (Kv v))))
    (terminal : ∀ v, Matrix (Fin 3 → Fin bits → Fin 2) (Fin 2 → Fin width) (MvPolynomial ι (Kv v)))
    (hn : ∀ v, (layers v).length = depth)
    (hlayers : ∀ v, ∀ p ∈ layers v, ∀ i j, (p i j).totalDegree ≤ deg)
    (hterminal : ∀ v i j, (terminal v i j).totalDegree ≤ deg)
    (point : ∀ v, ι → Kv v) (nodes : ∀ v, ι → Fin (copies * ((depth + 1) * deg) + 1) → Kv v)
    (hinj : ∀ v a, Function.Injective (nodes v a))
    (W : ∀ v, List (Matrix (Fin 3 → Fin bits → Fin 2) (Fin 3 → Fin bits → Fin 2) (Kv v))) (E : ∀ v, Matrix (Fin 3 → Fin bits → Fin 2) (Fin 2 → Fin width) (Kv v))
    (major : ↥places → ℝ) (accuracy : ℝ) (hB : ∀ v, 1 ≤ major v)
    (hw : ∀ v, List.Forall₂ (fun (Y : Matrix (Fin 3 → Fin bits → Fin 2) (Fin 3 → Fin bits → Fin 2) (Kv v))
      (p : Matrix (Fin 3 → Fin bits → Fin 2) (Fin 3 → Fin bits → Fin 2) (MvPolynomial ι (Kv v))) =>
      ∀ i j, localPair (major v) ((2 : ℝ) ^ (-30 * accuracy) * major v) (Y i j)
        (MvPolynomial.eval (point v) (p i j))) (W v) (layers v))
    (hend : ∀ v i j, localPair (major v) ((2 : ℝ) ^ (-30 * accuracy) * major v)
      (E v i j) (MvPolynomial.eval (point v) (terminal v i j)))
    (original : (Fin copies → (Fin 3 → Fin bits → Fin 2)) × (Fin copies → (Fin 2 → Fin width)) → F)
    (T : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((depth + 1) * deg) + 1)) →
      (Fin copies → (Fin 3 → Fin bits → Fin 2)) × (Fin copies → (Fin 2 → Fin width)) → F)
    (hA : ∀ v ij, embed v (original ij) = pathTensor ((W v).prod * E v) ij.1 ij.2)
    (hT : ∀ v a ij, embed v (T v.val a ij) =
      pathTensor (((layers v).prod * terminal v).map (MvPolynomial.eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (ξ : F) (bound : ↥places → ℝ) (hbound : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖embed v (T v.val a ij)‖ ≤ bound v)
    (charge : ↥places → ℝ) (hcost : ∀ v, ‖embed v ξ‖ * (major v ^ (depth+1) * (major v ^ (depth+1)) ^ copies)
      ≤ (2 : ℝ) ^ charge v) (hcharge : ∀ v, charge v + q ≤ 30 * accuracy)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (hnodes : (copies * ((depth + 1) * deg) + 1) ≤ sampledIndex S primes aux ^ D)
    (hs : ∀ v ∈ places, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ places →
      ∀ j, localMultiple (2 ^ q) (R m : Set F) (ξ * original j))
    (P : ((ChainEntries bits width copies) → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt (identityPower bits width copies) P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : P (identityPower bits width copies) = (copies : ℝ) * ideal)
    {Systems σ Terms J : Type} [Fintype Terms] [Nonempty Terms] [Nonempty Systems]
    (degree r : ℕ)
    (hprecision : m ≤ r*degree)
    (φ : Systems → (((i : ChainSites bits) → siteBasis bits width copies i) → ℂ) → ℝ)
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites bits) → Fin n → siteBasis bits width copies i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum (siteBasis bits width copies) (PairedIndex r degree Terms) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis bits width copies i)
      (Fin (n * k + 1)) (χ b n))
    (base : ℝ) (hdiam : 0 < diam) (hbase : 0 ≤ base)
    (ho : diam * (log (Fintype.card (PairedIndex r degree Terms)) / log 2) ≤ overhead)
    (hbaseEq : base = (copies : ℝ) * ∑ i ∈ s, cost i)
    (hP : ∀ Y, P Y = ⨆ b, diam * (log (φ b (grouped bits width copies Y)) / log 2))
    {G : Type} [Field G] [NumberField G] [Algebra G F] [FiniteDimensional G F] [Algebra G ℂ]
    (imag : G) (himag : imag ^ 2 = -1)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[G] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (radius B₁ C₁ D₁ : ℝ) (hacc : 0 < accuracy) (hrad : 2 ≤ radius)
    (hdegree : radius ^ (-C₁) * (Module.finrank ℚ G : ℝ) < 2)
    (cover : DiscCover F)
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, T v i j ≠ 0,
      discCost (shiftFraction q (T v i) ht) ≤ accuracy * radius ^ (B₁ - 1))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (read : (Fin 3 → Fin bits → Fin 2) → (Fin 2 → Fin width) → Z →L[ℂ] ℂ)
    (hc : ∀ u v, ‖read u v‖ ≤ 1)
    (X Y : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((depth + 1) * deg) + 1)) →
      (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ v ∈ places, ∀ i, ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (T v i (r,c)) = ∏ k : Fin copies, read (r k) (c k) (X v i σ))
    (gap : ℝ) (hg0 : 0 ≤ gap) (hg1 : gap ≤ 1)
    (he : ∀ v ∈ places, ∀ i, ∀ j ∈ Finset.univ.filter good, ‖X v i j - Y v i j‖ ≤ gap)
    (bad : ∀ v ∈ places, ∀ i, (∑ j ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card (StationStreams bits width copies)) * ‖X v i j‖ ^ copies) ≤
      (2 : ℝ) ^ (accuracy * radius ^ (B₁ - 1)))
    (discBudget : ∀ v ∈ places, ∀ i, (∑ j ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card (StationStreams bits width copies)) *
        (copies * gap * (‖X v i j‖ + 1) ^ copies)) ≤
      (2 : ℝ) ^ (-(accuracy * radius ^ D₁) + 2 * accuracy * radius ^ (B₁ - 1)))
    (a₀ b₀ : ℝ) (ha : ‖traceVector (identityPower bits width copies ∘ streamEntries bits width copies) - rawVector ξ original‖ ≤ a₀)
    (mass loss : ℝ) (hmass : 0 ≤ mass)
    (network : ∀ lift : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((depth + 1) * deg) + 1)) → F,
      (∀ v ∈ places, ∀ i, ∀ τ ∈ Finset.univ.filter good, ‖τ (lift v i)‖ ≤ (2 : ℝ) ^ (accuracy * radius ^ (B₁ + C₁ + 2))) →
      ∃ (digitsRe digitsIm : σ → Fin (2*r+1) → ℤ)
        (weights : Terms → MvPolynomial σ ℤ) (entries : Terms → J → MvPolynomial σ ℤ)
        (p : PairedIndex r degree Terms → J → ℂ[X]) (e : PairedIndex r degree Terms → ℕ)
        (coord : ChainEntries bits width copies → Fin copies → J),
      (∀ x, (networkPower copies weights entries x).totalDegree ≤ degree) ∧
      (∀ k i, (p k i).natDegree ≤ e k) ∧
      (∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inl k) j).eval 0 =
        radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
      (∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inr k) j).eval 0 =
        star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
      (∀ b k, ∀ z : ℂ, z ≠ 0 →
        diam * (log (φ b (fun j => ∏ i, (p k (coord ((groupLegs bits width copies).symm j) i)).eval z)) /
          log 2) ≤ base) ∧
      (∀ j : StationStreams bits width copies,
        let Q := shiftedNetwork (networkPower copies weights entries
          (coord (streamEntries bits width copies j))) degree r
          (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
        (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass) ∧
      ‖(∑ v ∈ places, ∑ i, ∑ σ ∈ Finset.univ.filter good, σ (lift v i) • sampleTensorFrob read copies (Y v i σ)) - traceVector (fun j =>
      let z := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
        (networkPower copies weights entries (coord (streamEntries bits width copies j)))
      (z + star z).re)‖ ≤ loss)
    (htail : loss + Real.sqrt (Fintype.card (StationStreams bits width copies)) *
      (2 * mass / (2 : ℝ)^m) ≤ b₀)
    (herr : a₀ + (∑ _v ∈ places, ∑ _i : ι → Fin (copies * ((depth + 1) * deg) + 1), discTraceError accuracy radius B₁ C₁ D₁) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ (copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      ((copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2) :
    ∃ N : ℕ, 0 < N ∧ N ≤ sampledIndex S primes aux ^ D ∧
      ∃ t : TraceData (MvPolynomial.aeval x f) (equationSpace ℂ S) Φ
        (fun _ : Option (ι → Fin N) => 1)
        (fun i => MvPolynomial.aeval (gridPoint a i) f) (gridJet k τ U f a) none
        ((2:ℝ)^((sampledIndex S primes aux)^4))⁻¹, TraceCongruences t := by
  have incl : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F y ∈ R M := by
    intro M hM y
    have h1 : (1 : RingOfIntegers F) ∉ M := by
      intro hone
      apply hM.ne_top
      apply top_unique
      intro z _
      simpa using M.mul_mem_left z hone
    simpa using loc M hM y 1 h1
  obtain ⟨c, hresidual⟩ := small_path_residual places R Kv embed hdense ultra hr copies deg depth
    layers terminal hn hlayers hterminal point nodes hinj W E major accuracy hB hw hend
    original T hA hT q ξ bound hbound hsize charge hcost hcharge hnorm
  let model := fun (v : Ideal (RingOfIntegers F)) (i : ι → Fin (copies * ((depth + 1) * deg) + 1)) (z : F) =>
    ∑ σ ∈ Finset.univ.filter good, σ z • sampleTensorFrob read copies (Y v i σ)
  have select : ∀ v ∈ places, ∀ i, ∀ b : F, ∃ z, z - b ∈ sampleShift q R (T v i) ∧
      ‖rawVector z (T v i) - model v i z‖ ≤ discTraceError accuracy radius B₁ C₁ D₁ ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ) ^ (accuracy * radius ^ (B₁ + C₁ + 2)) := by
    intro v hv i b
    exact discSampleBound imag himag q copies R (T v i) good hgood hconj
      accuracy radius B₁ C₁ D₁ _ hacc hrad hdegree le_rfl incl cover (hdisc v hv i)
      read hc (X v i) (Y v i) (site v hv i) hg0 hg1 (he v hv i) (bad v hv i)
      (discBudget v hv i) b
  obtain ⟨lift, hz', hcong, he⟩ := sample_grid_lifts q ξ places R T hs loc
    (fun v i z => ‖rawVector z (T v i) - model v i z‖ ≤ discTraceError accuracy radius B₁ C₁ D₁ ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ) ^ (accuracy * radius ^ (B₁ + C₁ + 2))) select c
  obtain ⟨digitsRe,digitsIm,weights,entries,p,e,coord,h,hp,hz,hstar,main,hcoeff,happrox⟩ :=
    network lift (fun v hv i => (he v hv i).2)
  let data' : SmallLocalData (MvPolynomial.aeval x f) F (StationStreams bits width copies) q R := {
    L := ι → Fin (copies * ((depth + 1) * deg) + 1)
    s := places
    samples := fun _ => Finset.univ
    ξ := ξ
    A := original
    lift := lift
    T := T
    c := c
    D := fun m v i => sampleDenominator (R m) (T v i)
    hden := fun _ _ _ _ _ _ _ hb j => hb j
    hzero := fun m hm' v hv hne i _ => hz' m hm' v hv hne i
    hcong := fun m hs hm' i _ => hcong m hs hm' i
    hres := fun _ => hresidual
    residual := hresidual
    hout := hξ }
  exact smallJetTrace τ U a f x Φ S primes aux _ D (Nat.succ_pos _) hnodes
    bits width copies hd m q hm hq R frac data' places ξ original lift T rfl P diam delta cmp
    s cost u len C H γ ε scale data ideal δ hstep hu hlen hγ hdim hgap hideal hslack
    overhead tol Dhalf hD hq' hY degree r digitsRe digitsIm hprecision weights entries h
    p e hp hz hstar coord φ χ mult sumSites powSites base hdiam hbase ho main hbaseEq hP
    (fun v i => model v i (lift v i)) (fun _ _ => discTraceError accuracy radius B₁ C₁ D₁) a₀ b₀ ha (fun v hv i => (he v hv i).1)
    mass loss hmass hcoeff happrox
    htail herr htol hsmall size small budget

end Q484.Quant

