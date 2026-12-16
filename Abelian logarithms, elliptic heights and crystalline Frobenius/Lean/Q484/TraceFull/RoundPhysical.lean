import Q484.TraceFull.RoundNetwork
import Q484.Criterion.PhysicalChain

namespace Q484.TraceFull
open Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t : ℕ} {V L σ : Type} [Fintype L]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem roundPhysicalNetwork {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Systems : Type}
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) (ha : 0 < diam) (hb : 0 ≤ base) (hn : ∀ b T, 0 ≤ φ b T)
    (mask : σ → Option Bool) (i₀ i₁ : σ) (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (D : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I I σ)
    (P : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix I J σ)
    (Q : ↥places × L × (F →ₐ[ℚ] ℂ) → (Fin (m*s) → Fin 2) → ℕ → Matrix J I σ)
    (R : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix I (EndIndex (m*s) (Fintype.card (sliceData H m N s))) σ)
    (A : ↥places × L × (F →ₐ[ℚ] ℂ) → Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) I σ)
    (z : σ → ℂ) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) (j : SliceSlot H m N s), good k.1.val k.2.1 k.2.2 → ((A k).map z * gaugeProduct (fun i =>
        (D k (sliceWord H m N s j) i).map z + (P k (sliceWord H m N s j) i).map z *
        (Q k (sliceWord H m N s j) i).map z) (m*s) * (R k).map z)
        (sliceOutput H m N s j) (sliceInput H m N s j) =
        coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
    (upper : ∀ b k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      φ b (chainOutput (fun u i => (D k u i).map w + (P k u i).map w * (Q k u i).map w)
        ((R k).map w) ((A k).map w)) ≤ exp (base * log 2 / diam)) :
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) I (I ⊕ J)) : ℝ)^t
    ∀ lift : V → L → F,
      (∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (good v i),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) →
    ∃ (digitsRe digitsIm : (↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ)
      (w : (↥places × L × (F →ₐ[ℚ] ℂ)) → MvPolynomial ((↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ) ℤ)
      (d : (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot H m N s → MvPolynomial ((↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ) ℤ),
      ∃ p : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → ℕ,
    ∃ pos : ChainEntries (m*s) (Fintype.card (sliceData H m N s)) t → Fin t → SliceSlot H m N s,
    (∀ x, (networkPower t w d x).totalDegree ≤ degree) ∧
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (d k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (d k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (pos ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base) ∧
    (∀ j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t,
      let Q := shiftedNetwork (networkPower t w d
        (pos (streamEntries _ _ _ j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass * (2 * (2 * (r : ℝ) + 1))^degree) ∧
    ‖(∑ v ∈ places, ∑ i : L,
      ∑ τ ∈ Finset.univ.filter (good v i),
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
      (fun _ k j => ((A k).map z * gaugeProduct (fun i =>
        (D k (sliceWord H m N s j) i).map z + (P k (sliceWord H m N s j) i).map z *
        (Q k (sliceWord H m N s j) i).map z) (m*s) * (R k).map z)
        (sliceOutput H m N s j) (sliceInput H m N s j))
      (fun _ _ => ⟨z,hm,hz,hr,fun _ _ => rfl⟩) upper
  obtain ⟨w,hmask,hbound,hrange,heval⟩ := hpath () trivial
  exact roundActualNetwork (t := t) good places coord Y stable hy left right first second w mask
    hmask (fun k j hk => (heval k j).trans (he k j hk)) r B scale radius β γ hB hbound hrange hw hw' φ diam base
    (maskedGauge (ι := I) r degree diam base ha hb φ hn (slicePosition H m N s t)
      (pathEntry left right first second) mask chain)

end Q484.TraceFull
