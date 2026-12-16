import Q484.Quant.ActualNetwork
import Q484.Criterion.PhysicalChain

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t n : ℕ} {V ι σ : Type} [Fintype ι] [DecidableEq ι]


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem actualPhysicalNetwork {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → (ι → Fin n) → (F →ₐ[ℚ] ℂ) → E)
    (hy : ∀ v ∈ places, ∀ i (φ : F →ₐ[L] ℂ) a b,
      coord a b (Y v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord a b (Y v i (φ.restrictScalars ℚ))))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Systems : Type}
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) (ha : 0 < diam) (hb : 0 ≤ base) (hn : ∀ b T, 0 ≤ φ b T)
    (mask : σ → Option Bool) (i₀ i₁ : σ) (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (D : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I I σ)
    (P : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I J σ)
    (Q : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix J I σ)
    (R : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → Matrix I (EndIndex (m*s) (Fintype.card (sliceData H m N s))) σ)
    (A : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) I σ)
    (z : σ → ℂ) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (he : ∀ k (j : SliceSlot H m N s), ((A k).map z * gaugeProduct (fun i =>
        (D k (sliceWord H m N s j) i).map z + (P k (sliceWord H m N s j) i).map z *
        (Q k (sliceWord H m N s j) i).map z) (m*s) * (R k).map z)
        (sliceOutput H m N s j) (sliceInput H m N s j) =
        coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (upper : ∀ b k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      φ b (chainOutput (fun u i => (D k u i).map w + (P k u i).map w * (Q k u i).map w)
        ((R k).map w) ((A k).map w)) ≤ exp (base * log 2 / diam)) :
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) I (I ⊕ J)) : ℝ)^t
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
  intro degree mass
  obtain ⟨left,right,first,second,hpath,chain⟩ :=
    physicalChain (h := H) (m := m) (N := N) (s := s) (t := t)
      D P Q R A mask i₀ i₁ h₀ h₁ φ base diam r B (fun _ : Unit => True)
      (fun _ k j => coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
      (fun _ _ => ⟨z,hm,hz,hr,he⟩) upper
  obtain ⟨w,hmask,hbound,hrange,heval⟩ := hpath () trivial
  exact actualNetwork (t := t) imag himag places coord Y hy left right first second w mask
    hmask heval r B scale radius β γ hB hbound hrange hw hw' φ diam base
    (maskedGauge (ι := I) r degree diam base ha hb φ hn (slicePosition H m N s t)
      (pathEntry left right first second) mask chain)

end Q484.Quant
