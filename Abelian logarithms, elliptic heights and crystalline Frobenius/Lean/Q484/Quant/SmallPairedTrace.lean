import Q484.Quant.SmallSelectedTrace
import Q484.Criterion.JetTrace

namespace Q484.Quant
open Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]

/- Build trace data from the paired network and the chosen finite lifts. -/
set_option maxHeartbeats 1600000 in
theorem smallPairedTrace {fp : K}
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (d f : I → ℂ) (Z : I → E)
    (a : I) (radius : ℝ) {F A : Type} [Field F] [NumberField F]
    (bits width copies : ℕ) (hd : 0 < width)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : SmallLocalData fp F (StationStreams bits width copies) q R)
    {L : Type} [Fintype L] (places : Finset (Ideal (RingOfIntegers F))) (ξ : F)
    (original : StationStreams bits width copies → F)
    (lift : Ideal (RingOfIntegers F) → L → F)
    (T : Ideal (RingOfIntegers F) → L → StationStreams bits width copies → F)
    (hX : B.X = rawTraceArray places (fun _ => Finset.univ) ξ original lift T)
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
    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ (StationStreams bits width copies))
    (err : Ideal (RingOfIntegers F) → L → ℝ)
    (a₀ b₀ : ℝ) (ha : ‖traceVector (identityPower bits width copies ∘ streamEntries bits width copies) - rawVector ξ original‖ ≤ a₀)
    (he : ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) - model v i‖ ≤ err v i)
    (hb : ‖(∑ v ∈ places, ∑ i, model v i) - traceVector ((fun j => (pairedTruncation degree r m
      (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (networkPower copies weights entries (coord j))).re) ∘ streamEntries bits width copies)‖ ≤ b₀)
    (herr : a₀ + (∑ v ∈ places, ∑ i, err v i) + b₀ ≤ tol)
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ (copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      ((copies : ℝ) * ideal + diam * (Real.log (Fintype.card (ChainEntries bits width copies)) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < (copies : ℝ) * γ / 2) :
    ∃ D : TraceData fp W Φ d f Z a radius, TraceCongruences D := by
  obtain ⟨n, Y, hr, hy, M⟩ := pairedChainModel bits width copies degree r m
    digitsRe digitsIm hprecision weights entries h p e hp hz hstar coord φ χ mult sumSites
    powSites diam base overhead hdiam hbase ho main
  rw [← hP Y, hbaseEq] at M
  have hreal : (fun j => (pairedTruncation degree r m
      (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (networkPower copies weights entries (coord j))).re) = Y := by
    funext j
    rw [← hy j]
    rfl
  rw [hreal] at hb
  exact smallSelectedTrace W Φ d f Z a radius bits width copies hd m q hm hq R frac
    B places ξ original lift T hX (fun _ => {-(m : ℤ)}) (fun j _ => n j) Y hr
    P diam delta cmp s cost u len C H γ ε scale data ideal δ hstep hu hlen hγ
    hdim hgap hideal hslack overhead tol Dhalf hD hq' hY (fun _ _ _ _ _ => M)
    model err a₀ b₀ ha he hb herr htol hsmall size small budget

end Q484.Quant

namespace Q484.Quant
open Q484.Criterion NumberField Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real Q484.Main Q484.Stopping
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/- The grid size, true evaluation, stopped section and sampled index in
selected_grid_jets are fixed here before any trace witnesses are used. -/
set_option maxHeartbeats 1600000 in
theorem smallJetTrace {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (x : ι → K)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (S : Set ((Fin k → Letter ι) → ℤ))
    (primes : Finset ℕ) (aux L D : ℕ) (hL : 0 < L)
    (hnodes : L ≤ sampledIndex S primes aux ^ D) {F A : Type} [Field F] [NumberField F]
    (bits width copies : ℕ) (hd : 0 < width)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : SmallLocalData (MvPolynomial.aeval x f) F (StationStreams bits width copies) q R)
    (places : Finset (Ideal (RingOfIntegers F))) (ξ : F)
    (original : StationStreams bits width copies → F)
    (lift : Ideal (RingOfIntegers F) → (ι → Fin L) → F)
    (T : Ideal (RingOfIntegers F) → (ι → Fin L) → StationStreams bits width copies → F)
    (hX : B.X = rawTraceArray places (fun _ => Finset.univ) ξ original lift T)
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
    (model : Ideal (RingOfIntegers F) → (ι → Fin L) → EuclideanSpace ℂ (StationStreams bits width copies))
    (err : Ideal (RingOfIntegers F) → (ι → Fin L) → ℝ)
    (a₀ b₀ : ℝ) (ha : ‖traceVector (identityPower bits width copies ∘ streamEntries bits width copies) - rawVector ξ original‖ ≤ a₀)
    (he : ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) - model v i‖ ≤ err v i)
    (mass loss : ℝ) (hmass : 0 ≤ mass)
    (hcoeff : ∀ j : StationStreams bits width copies,
      let Q := shiftedNetwork (networkPower copies weights entries
        (coord (streamEntries bits width copies j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass)
    (happrox : ‖(∑ v ∈ places, ∑ i, model v i) - traceVector (fun j =>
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
  refine ⟨L,hL,hnodes,?_⟩
  refine smallPairedTrace (equationSpace ℂ S) Φ _ _ _ _ _
    bits width copies hd m q hm hq R frac B places ξ original lift T hX P diam delta cmp
    s cost u len C H γ ε scale data ideal δ hstep hu hlen hγ hdim hgap hideal hslack
    overhead tol Dhalf hD hq' hY degree r digitsRe digitsIm hprecision weights entries h
    p e hp hz hstar coord φ χ mult sumSites powSites base hdiam hbase ho main hbaseEq hP
    model err a₀ b₀ ha he ?_ herr htol hsmall size small budget
  exact (pairedTail degree r m (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
    (fun j => networkPower copies weights entries (coord (streamEntries bits width copies j)))
    (fun j => h _) _ loss mass hmass happrox hcoeff).trans htail

end Q484.Quant


