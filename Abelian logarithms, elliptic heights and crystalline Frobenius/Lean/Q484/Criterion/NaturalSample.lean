import Q484.Criterion.SingleEmbedding
import Q484.Criterion.CorrectedFrob
import Q484.Tensor.SliceTraceOutput

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth

private theorem naturalSumApply {I J : Type*} [Fintype J] (s : Finset I)
    (f : I → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluate the selected embedding model at the stream coordinate used by
sliceTraceOutput. The weights remain those of assemble_natural_joint. -/
theorem naturalSample {H m N s t : ℕ} (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : (F →ₐ[ℚ] ℂ) → E) (z : F)
    (hy : ∀ (φ : F →ₐ[L] ℂ) i j,
      coord i j (Y (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord i j (Y (φ.restrictScalars ℚ))))
    (j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) :
    let x := (sliceStreams H m N s t).symm j
    (∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
      τ z • sampleTensorFrob coord t (Y τ)) x =
      ∑ φ : F →ₐ[L] ℂ,
        let w := φ z * ∏ k, coord (x.1 k) (x.2 k) (Y (φ.restrictScalars ℚ))
        w + star w := by
  intro x
  rw [naturalSumApply, pairedProlongation_sum imag himag]
  apply Finset.sum_congr rfl
  intro φ _
  change (φ z * ∏ k, coord (x.1 k) (x.2 k) (Y (φ.restrictScalars ℚ))) +
    star (φ z) * (∏ k, coord (x.1 k) (x.2 k)
      (Y (conjEmbedding (φ.restrictScalars ℚ)))) = _
  simp only [hy, star_mul, star_prod, mul_comm]

end Q484.Criterion
