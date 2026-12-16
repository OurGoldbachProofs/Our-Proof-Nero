import Q484.Quant.SmallPairedTrace
import Q484.Quant.SmallResidual
import Q484.Criterion.SampleLifts

namespace Q484.Quant
open Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/- The grid size, true evaluation, stopped section and sampled index in
selected_grid_jets are fixed here before any trace witnesses are used. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
theorem smallPathJetTrace {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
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
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ places → ∀ j, original j ∈ R m)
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
    (digitsRe digitsIm : σ → Fin (2*r+1) → ℤ) (hprecision : m ≤ r*degree)
    (weights : Terms → MvPolynomial σ ℤ) (entries : Terms → J → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower copies weights entries x).totalDegree ≤ degree)
    (p : PairedIndex r degree Terms → J → ℂ[X]) (e : PairedIndex r degree Terms → ℕ)
    (hp : ∀ k i, (p k i).natDegree ≤ e k)
    (hz : ∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))
    (hstar : ∀ k : Fin (2*r*degree+1) × Terms, ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)))
    (coord : ChainEntries bits width copies → Fin copies → J)
    (φ : Systems → (((i : ChainSites bits) → siteBasis bits width copies i) → ℂ) → ℝ)
    (χ : Systems → ∀ n : ℕ, (((i : ChainSites bits) → Fin n → siteBasis bits width copies i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum (siteBasis bits width copies) (PairedIndex r degree Terms) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis bits width copies i)
      (Fin (n * k + 1)) (χ b n))
    (base : ℝ) (hdiam : 0 < diam) (hbase : 0 ≤ base)
    (ho : diam * (log (Fintype.card (PairedIndex r degree Terms)) / log 2) ≤ overhead)
    (main : ∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (coord ((groupLegs bits width copies).symm j) i)).eval z)) /
        log 2) ≤ base) 
    (hbaseEq : base = (copies : ℝ) * ∑ i ∈ s, cost i)
    (hP : ∀ Y, P Y = ⨆ b, diam * (log (φ b (grouped bits width copies Y)) / log 2))
    (model : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((depth + 1) * deg) + 1)) → F → EuclideanSpace ℂ (StationStreams bits width copies))
    (err : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((depth + 1) * deg) + 1)) → ℝ)
    (a₀ b₀ : ℝ) (ha : ‖traceVector (identityPower bits width copies ∘ streamEntries bits width copies) - rawVector ξ original‖ ≤ a₀)
    (valid : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((depth + 1) * deg) + 1)) → F → Prop)
    (select : ∀ v ∈ places, ∀ i, ∀ b : F, ∃ z, z - b ∈ sampleShift q R (T v i) ∧
      ‖rawVector z (T v i) - model v i z‖ ≤ err v i ∧ valid v i z)
    (mass loss : ℝ) (hmass : 0 ≤ mass)
    (hcoeff : ∀ j : StationStreams bits width copies,
      let Q := shiftedNetwork (networkPower copies weights entries
        (coord (streamEntries bits width copies j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass)
    (happrox : ∀ lift : Ideal (RingOfIntegers F) → (ι → Fin (copies * ((depth + 1) * deg) + 1)) → F,
      (∀ v ∈ places, ∀ i, valid v i (lift v i)) →
      ‖(∑ v ∈ places, ∑ i, model v i (lift v i)) - traceVector (fun j =>
      let z := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
        (networkPower copies weights entries (coord (streamEntries bits width copies j)))
      (z + star z).re)‖ ≤ loss)
    (htail : loss + Real.sqrt (Fintype.card (StationStreams bits width copies)) *
      (2 * mass / (2 : ℝ)^m) ≤ b₀)
    (herr : a₀ + (∑ v ∈ places, ∑ i, err v i) + b₀ ≤ tol)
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
  obtain ⟨c, hc⟩ := small_path_residual places R Kv embed hdense ultra hr copies deg depth
    layers terminal hn hlayers hterminal point nodes hinj W E major accuracy hB hw hend
    original T hA hT q ξ bound hbound hsize charge hcost hcharge hnorm
  obtain ⟨lift, hz', hcong, he⟩ := sample_grid_lifts q ξ places R T hs loc
    (fun v i z => ‖rawVector z (T v i) - model v i z‖ ≤ err v i ∧ valid v i z) select c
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
    hres := fun _ => hc
    residual := hc
    hout := by
      intro M hm hs j
      obtain ⟨b, hb, he⟩ := hξ M hm hs
      exact ⟨b * original j, (R M).mul_mem hb (hint M hm hs j), by rw [he, mul_assoc]⟩ }
  exact smallJetTrace τ U a f x Φ S primes aux _ D (Nat.succ_pos _) hnodes
    bits width copies hd m q hm hq R frac data' places ξ original lift T rfl P diam delta cmp
    s cost u len C H γ ε scale data ideal δ hstep hu hlen hγ hdim hgap hideal hslack
    overhead tol Dhalf hD hq' hY degree r digitsRe digitsIm hprecision weights entries h
    p e hp hz hstar coord φ χ mult sumSites powSites base hdiam hbase ho main hbaseEq hP
    (fun v i => model v i (lift v i)) err a₀ b₀ ha (fun v hv i => (he v hv i).1)
    mass loss hmass hcoeff (happrox lift (fun v hv i => (he v hv i).2))
    htail herr htol hsmall size small budget

end Q484.Quant

