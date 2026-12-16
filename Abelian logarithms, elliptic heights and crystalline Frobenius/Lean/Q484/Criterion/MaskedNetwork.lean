import Q484.Criterion.NaturalEvaluation
import Q484.Criterion.PrescribedDigits
import Q484.Criterion.ShiftedMass
import Q484.Criterion.JointJet

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t n : ℕ} {V ι σ : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2500000 in
theorem maskedNetwork
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → (ι → Fin n) → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → (ι → Fin n) → F)
    (hy : ∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ) a b,
      coord a b (Y v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord a b (Y v i (φ.restrictScalars ℚ))))
    (z : σ → ℂ)
    (mask : σ → Option Bool) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (weights : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → MvPolynomial σ ℤ)
    (entries : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → SliceSlot H m N s → MvPolynomial σ ℤ)
    (hw : ∀ k, eval₂ (Int.castRingHom ℂ) z (weights k) = k.2.2 (lift k.1.val k.2.1))
    (he : ∀ k j, eval₂ (Int.castRingHom ℂ) z (entries k j) =
      coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (degree r : ℕ) (B mass : ℝ) (hB : 1 ≤ B)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B)
    (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hd : ∀ x, (networkPower t weights entries x).totalDegree ≤ degree)
    (hmass : ∀ x, let Q := networkPower t weights entries x
      (∑ e ∈ Q.support, ‖(Q.coeff e : ℂ)‖) ≤ mass)
    {Systems : Type}
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ)
    (degenerate : ∀ digitsRe digitsIm : σ → Fin (2*r+1) → ℤ,
      (∀ i j, (digitsRe i j).natAbs < 2 ∧ (digitsIm i j).natAbs < 2) →
      (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
        radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) y
          (MvPolynomial.X i) = if b then 1 else 0) →
      ∃ p : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base)) :
    ∃ digitsRe digitsIm : σ → Fin (2*r+1) → ℤ,
      ∃ p : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base) ∧
    (∀ j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t,
      let Q := shiftedNetwork (networkPower t weights entries
        (slicePosition H m N s t (streamEntries _ _ _ j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass * (2 * (2 * (r : ℝ) + 1))^degree) ∧
    ‖(∑ v ∈ places, ∑ i : ι → Fin n,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) -
      traceVector (fun j =>
        let w := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
          (networkPower t weights entries (slicePosition H m N s t (streamEntries _ _ _ j)))
        (w + star w).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree))) := by
  obtain ⟨u,v,hu,herr,hcoeff,hmask⟩ := networkDigitsWithMask r z mask hr hm
  obtain ⟨p,e,hp,hzero,hstar,hmain⟩ := degenerate u v hu hmask
  refine ⟨u,v,p,e,hp,hzero,hstar,hmain,?_,?_⟩
  · intro j
    let x := slicePosition H m N s t (streamEntries _ _ _ j)
    have hm : (∑ i ∈ (networkPower t weights entries x).support,
        |((networkPower t weights entries x).coeff i : ℝ)|) ≤ mass := by
      simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using hmass x
    exact shiftedNetwork_mass _ degree r (fun i => gaussianDigit r (u i) (v i)) (hd x) hm
      (fun i => gaussianDigit_natDegree_le r (u i) (v i)) hcoeff
  · refine naturalEvaluation imag himag places coord Y lift hy z weights entries hw he
      degree r u v B (2 / (2 : ℝ)^r) mass hB (by positivity) hz ?_ hd hmass
    intro i
    simpa only [radixEval, MvPolynomial.eval₂Hom_X'] using herr i

end Q484.Criterion

