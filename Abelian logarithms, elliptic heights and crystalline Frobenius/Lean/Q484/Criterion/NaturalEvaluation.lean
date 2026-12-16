import Q484.Criterion.NaturalSum
import Q484.Criterion.PairedSampleError
import Q484.Criterion.NetworkSensitivity

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t n : ℕ} {V ι σ : Type} [Fintype ι] [DecidableEq ι]

abbrev SliceSlot (H m N s : ℕ) :=
  (sliceWords m s × sliceEndpoint H m N s) × sliceEndpoint H m N s

noncomputable def slicePosition (H m N s t : ℕ)
    (j : ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t)
    (i : Fin t) : SliceSlot H m N s :=
  let x := (sliceEntries H m N s t).symm j
  (x.1 i, x.2 i)

set_option maxHeartbeats 1500000 in
theorem naturalEvaluation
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
    (weights : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → MvPolynomial σ ℤ)
    (entries : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → SliceSlot H m N s → MvPolynomial σ ℤ)
    (hw : ∀ k, eval₂ (Int.castRingHom ℂ) z (weights k) = k.2.2 (lift k.1.val k.2.1))
    (he : ∀ k j, eval₂ (Int.castRingHom ℂ) z (entries k j) =
      coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (d r : ℕ) (u v : σ → Fin (2*r+1) → ℤ)
    (B ε mass : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hz : ∀ i, ‖z i‖ + ε ≤ B)
    (herr : ∀ i, ‖z i - (gaussianDigit r (u i) (v i)).eval 2 / 2^r‖ ≤ ε)
    (hd : ∀ x, (networkPower t weights entries x).totalDegree ≤ d)
    (hmass : ∀ x, let Q := networkPower t weights entries x
      (∑ e ∈ Q.support, ‖(Q.coeff e : ℂ)‖) ≤ mass) :
    ‖(∑ v ∈ places, ∑ i : ι → Fin n,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) -
      traceVector (fun j =>
        let w := radixEval r (fun i => gaussianDigit r (u i) (v i)) 2
          (networkPower t weights entries (slicePosition H m N s t (streamEntries _ _ _ j)))
        (w + star w).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * (mass * ((d : ℝ) * ε * B^d))) := by
  rw [naturalSum (t := t) imag himag places coord Y lift hy]
  refine pairedSampleError (naturalTotal (L := L) (t := t) places coord Y lift)
    (fun j => radixEval r (fun i => gaussianDigit r (u i) (v i)) 2
      (networkPower t weights entries (slicePosition H m N s t (streamEntries _ _ _ j)))) ?_
  intro j
  let x := slicePosition H m N s t (streamEntries _ _ _ j)
  have hval : naturalTotal (L := L) (t := t) places coord Y lift j =
      eval₂ (Int.castRingHom ℂ) z (networkPower t weights entries x) := by
    change _ = eval₂Hom (Int.castRingHom ℂ) z (∑ k, weights k * ∏ i, entries k (x i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_prod]
    have hw' : eval₂Hom (Int.castRingHom ℂ) z (weights k) = _ := hw k
    rw [hw']
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (he k (x i)).symm
  rw [hval]
  refine (networkSensitivity t d r u v weights entries x z B ε hB hε hz herr (hd x)).trans ?_
  exact mul_le_mul_of_nonneg_right (hmass x) (by have := zero_le_one.trans hB; positivity)

end Q484.Criterion

