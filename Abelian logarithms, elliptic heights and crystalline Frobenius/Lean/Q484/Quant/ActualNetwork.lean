import Q484.Quant.SmallDisc
import Q484.Quant.StationCoordinate
import Q484.Criterion.MaskedPath

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t n : ℕ} {V ι σ : Type} [Fintype ι] [DecidableEq ι]

private theorem streamSumApply {U J : Type*} [Fintype J] (s : Finset U)
    (f : U → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]


theorem actualSampleSum (coord : (sliceWords m s × sliceEndpoint H m N s) →
    sliceEndpoint H m N s → E →L[ℂ] ℂ) (t : ℕ)
    (good : Finset (F →ₐ[ℚ] ℂ)) (x : F) (Y : (F →ₐ[ℚ] ℂ) → E) :
    (WithLp.toLp 2 (fun j =>
      (∑ τ ∈ good, τ x • sampleTensorFrob coord t (Y τ)) ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) =
    ∑ τ ∈ good, τ x • sampleTensorFrob (stationRead coord) t (Y τ) := by
  ext j : 1
  change (∑ τ ∈ good, τ x • sampleTensorFrob coord t (Y τ)) ((sliceStreams H m N s t).symm j) = _
  rw [streamSumApply, streamSumApply]
  rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem actualNetwork {I : Type} [Fintype I] {steps : ℕ}
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → (ι → Fin n) → (F →ₐ[ℚ] ℂ) → E)
    (hy : ∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ) a b,
      coord a b (Y v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord a b (Y v i (φ.restrictScalars ℚ))))
    (a b : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → SliceSlot H m N s → I → σ)
    (l g : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → SliceSlot H m N s → I → Fin steps → σ)
    (z : σ → ℂ)
    (mask : σ → Option Bool) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (he : ∀ k j, (∑ i, z (a k j i) * z (b k j i) *
      ∏ h, z (l k j i h) * z (g k j i h)) =
      coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Systems : Type}
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) :
    let degree := 1 + t * (2 + 2*steps)
    let mass := (Fintype.card (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card I : ℝ)^t
    let entries := pathEntry a b l g
    (∀ digitsRe digitsIm : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ,
      (∀ i j, (digitsRe i j).natAbs < 2 ∧ (digitsIm i j).natAbs < 2) →
      (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
        radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) y
          (MvPolynomial.X (Sum.inr i)) = if b then 1 else 0) →
      ∃ p : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base)) →
    ∀ lift : V → (ι → Fin n) → F,
      (∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) →
    ∃ (digitsRe digitsIm : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ)
      (w : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → MvPolynomial ((↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ σ) ℤ)
      (d : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → MvPolynomial ((↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ σ) ℤ),
      ∃ p : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ,
    ∃ pos : ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t → Fin t → SliceSlot H m N s,
    (∀ x, (networkPower t w d x).totalDegree ≤ degree) ∧
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (d k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (d k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (pos ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base) ∧
    (∀ j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t,
      let Q := shiftedNetwork (networkPower t w d
        (pos (streamEntries _ _ _ j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass * (2 * (2 * (r : ℝ) + 1))^degree) ∧
    ‖(∑ v ∈ places, ∑ i : ι → Fin n,
      ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob (stationRead coord) t (Y v i τ)) -
      traceVector (fun j =>
        let w := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
          (networkPower t w d (pos (streamEntries _ _ _ j)))
        (w + star w).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree))) := by
  intro degree mass entries degen lift valid
  let weights := pathWeight (T := ↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) σ
  obtain ⟨u,v,p,e,hp,hz₀,hstar,hmain,hcoeff,happrox⟩ :=
    maskedPath (t := t) imag himag places coord Y lift hy a b l g z mask hm he r B scale radius β γ
      hB valid hz hr hw hw' φ diam base degen
  refine ⟨u,v,weights,entries,p,e,slicePosition H m N s t,pathEntry_degree t a b l g,
    hp,hz₀,hstar,hmain,hcoeff,?_⟩
  simp only [actualSampleSum] at happrox
  exact happrox

end Q484.Quant

