import Q484.TraceFull.RoundPhysical

namespace Q484.TraceFull
open Q484.Quant Q484.Criterion Q484.Spectral Q484.Tensor Q484.Readout Polynomial Real
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem roundFinish (bits width copies m : ℕ)
    (P : (ChainEntries bits width copies → ℝ) → ℝ) (diam overhead : ℝ)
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
    (hP : ∀ Y, P Y = ⨆ b, diam * (log (φ b (grouped bits width copies Y)) / log 2))
    (model : EuclideanSpace ℂ (StationStreams bits width copies))
    (mass loss : ℝ) (hmass : 0 ≤ mass)
    (hcoeff : ∀ j : StationStreams bits width copies,
      let Q := shiftedNetwork (networkPower copies weights entries
        (coord (streamEntries bits width copies j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass)
    (happrox : ‖model - traceVector (fun j =>
      let z := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
        (networkPower copies weights entries (coord (streamEntries bits width copies j)))
      (z + star z).re)‖ ≤ loss) :
    ∃ rounded : ChainEntries bits width copies → ℝ,
      (∀ j, ∃ n : ℤ, rounded j = (n : ℝ) / 2 ^ m) ∧
      ‖model - traceVector (rounded ∘ streamEntries bits width copies)‖ ≤
        loss + Real.sqrt (Fintype.card (StationStreams bits width copies)) *
          (2 * mass / (2 : ℝ)^m) ∧
      P rounded ≤ base + overhead ∧
      Nonempty (ModelData (ChainEntries bits width copies) rounded (P rounded) base overhead) := by
  obtain ⟨n, Y, hr, hy, M⟩ := pairedChainModel bits width copies degree r m
    digitsRe digitsIm hprecision weights entries h p e hp hz hstar coord φ χ mult sumSites
    powSites diam base overhead hdiam hbase ho main
  rw [← hP Y] at M
  obtain ⟨M⟩ := M
  refine ⟨Y, ?_, ?_, M.bound, ⟨M⟩⟩
  · intro j
    rw [hr]
    exact dyadicTrunc_denominator {-(m : ℤ)} (fun _ => n j) m
  have hreal : (fun j => (pairedTruncation degree r m
      (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (networkPower copies weights entries (coord j))).re) = Y := by
    funext j
    rw [← hy j]
    rfl
  rw [← hreal]
  exact pairedTail degree r m (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
    (fun j => networkPower copies weights entries (coord (streamEntries bits width copies j)))
    (fun j => h _) model loss mass hmass happrox hcoeff

end Q484.TraceFull
