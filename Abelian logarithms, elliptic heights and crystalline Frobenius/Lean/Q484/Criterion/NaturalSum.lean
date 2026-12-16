import Q484.Criterion.NaturalSample

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t n : ℕ} {V ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def naturalTotal (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → (ι → Fin n) → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → (ι → Fin n) → F)
    (j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) : ℂ :=
  let x := (sliceStreams H m N s t).symm j
  ∑ k : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ),
    k.2.2 (lift k.1.val k.2.1) * ∏ i, coord (x.1 i) (x.2 i)
      (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ))

private theorem streamSumApply {U J : Type*} [Fintype J] (s : Finset U)
    (f : U → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

private theorem realPair (z : ℂ) : ((z + star z).re : ℂ) = z + star z := by
  apply Complex.ext <;> simp

theorem naturalSum (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → (ι → Fin n) → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → (ι → Fin n) → F)
    (hy : ∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ) a b,
      coord a b (Y v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord a b (Y v i (φ.restrictScalars ℚ)))) :
    (∑ v ∈ places, ∑ i : ι → Fin n,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) =
      traceVector (fun j =>
        let z := naturalTotal (L := L) (t := t) places coord Y lift j
        (z + star z).re) := by
  ext j : 1
  change (∑ v ∈ places, ∑ i : ι → Fin n,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) j =
      (((naturalTotal (L := L) (t := t) places coord Y lift j +
        star (naturalTotal (L := L) (t := t) places coord Y lift j)).re) : ℂ)
  rw [realPair, streamSumApply, ← Finset.sum_attach places]
  simp only [naturalTotal, Fintype.sum_prod_type, star_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [streamSumApply]
  apply Finset.sum_congr rfl
  intro i _
  exact naturalSample imag himag coord (Y v.val i) (lift v.val i) (hy v.val v.property i) j

end Q484.Criterion

