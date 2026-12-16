import Q484.Quant.ActualNetwork

namespace Q484.TraceFull
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t : ℕ} {V L σ : Type} [Fintype L]

noncomputable def roundWeight (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (x : F) (τ : F →ₐ[ℚ] ℂ) : ℂ := if good τ then τ x / 2 else 0

private theorem roundPair (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (stable : ∀ τ, good τ → good (conjEmbedding τ))
    (x : F) (f : (F →ₐ[ℚ] ℂ) → ℂ)
    (hf : ∀ τ, good τ → f (conjEmbedding τ) = star (f τ)) :
    (∑ τ ∈ Finset.univ.filter good, τ x * f τ) =
      ∑ τ, (roundWeight good x τ * f τ + star (roundWeight good x τ * f τ)) := by
  have hs : (∑ τ ∈ Finset.univ.filter good, star (τ x * f τ)) =
      ∑ τ ∈ Finset.univ.filter good, τ x * f τ := by
    refine Finset.sum_bij (fun τ _ => conjEmbedding τ) ?_ ?_ ?_ ?_
    · intro τ h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stable τ (Finset.mem_filter.mp h).2⟩
    · intro τ _ υ _ h
      exact (conjEmbedding_involutive F).injective h
    · intro τ h
      exact ⟨conjEmbedding τ, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, stable τ (Finset.mem_filter.mp h).2⟩, conjEmbedding_twice τ⟩
    · intro τ h
      rw [conjEmbedding_apply, hf τ (Finset.mem_filter.mp h).2, star_mul, mul_comm]
  calc
    _ = ∑ τ ∈ Finset.univ.filter good, (τ x * f τ / 2 + star (τ x * f τ) / 2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hs]
      ring
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : good τ
      · simp only [roundWeight, ite_eq_left h, star_mul, star_div₀, star_ofNat]
        ring
      · simp [roundWeight, h]

noncomputable def roundTotal (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)] (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → L → F)
    (j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) : ℂ :=
  let x := (sliceStreams H m N s t).symm j
  ∑ k : ↥places × L × (F →ₐ[ℚ] ℂ),
    roundWeight (good k.1.val k.2.1) (lift k.1.val k.2.1) k.2.2 * ∏ i, coord (x.1 i) (x.2 i)
      (Y k.1.val k.2.1 k.2.2)

private theorem streamSumApply {U J : Type*} [Fintype J] (s : Finset U)
    (f : U → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

private theorem realPair (z : ℂ) : ((z + star z).re : ℂ) = z + star z := by
  apply Complex.ext <;> simp

theorem roundSum (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → L → F)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ))) :
    (∑ v ∈ places, ∑ i : L,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (good v i),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) =
      traceVector (fun j =>
        let z := roundTotal good (t := t) places coord Y lift j
        (z + star z).re) := by
  ext j : 1
  change (∑ v ∈ places, ∑ i : L,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (good v i),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) j =
      (((roundTotal good (t := t) places coord Y lift j +
        star (roundTotal good (t := t) places coord Y lift j)).re) : ℂ)
  rw [realPair, streamSumApply, ← Finset.sum_attach places]
  simp only [roundTotal, Fintype.sum_prod_type, star_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [streamSumApply]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ τ ∈ Finset.univ.filter (good v.val i),
    τ (lift v.val i) • sampleTensorFrob coord t (Y v.val i τ)) ((sliceStreams H m N s t).symm j) = _
  rw [streamSumApply]
  let x := (sliceStreams H m N s t).symm j
  refine roundPair (good v.val i) (stable v.val v.property i) (lift v.val i)
    (fun τ => ∏ k, coord (x.1 k) (x.2 k) (Y v.val i τ)) ?_
  intro τ hτ
  simp only [star_prod, hy v.val v.property i τ hτ]

set_option maxHeartbeats 1500000 in
theorem roundEvaluation
    (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → L → F)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (z : σ → ℂ)
    (weights : ↥places × L × (F →ₐ[ℚ] ℂ) → MvPolynomial σ ℤ)
    (entries : ↥places × L × (F →ₐ[ℚ] ℂ) → SliceSlot H m N s → MvPolynomial σ ℤ)
    (hw : ∀ k, eval₂ (Int.castRingHom ℂ) z (weights k) = roundWeight (good k.1.val k.2.1) (lift k.1.val k.2.1) k.2.2)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) j, good k.1.val k.2.1 k.2.2 → eval₂ (Int.castRingHom ℂ) z (entries k j) =
      coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
    (d r : ℕ) (u v : σ → Fin (2*r+1) → ℤ)
    (B ε mass : ℝ) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hz : ∀ i, ‖z i‖ + ε ≤ B)
    (herr : ∀ i, ‖z i - (gaussianDigit r (u i) (v i)).eval 2 / 2^r‖ ≤ ε)
    (hd : ∀ x, (networkPower t weights entries x).totalDegree ≤ d)
    (hmass : ∀ x, let Q := networkPower t weights entries x
      (∑ e ∈ Q.support, ‖(Q.coeff e : ℂ)‖) ≤ mass) :
    ‖(∑ v ∈ places, ∑ i : L,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (good v i),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) -
      traceVector (fun j =>
        let w := radixEval r (fun i => gaussianDigit r (u i) (v i)) 2
          (networkPower t weights entries (slicePosition H m N s t (streamEntries _ _ _ j)))
        (w + star w).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * (mass * ((d : ℝ) * ε * B^d))) := by
  rw [roundSum (t := t) good places coord Y lift stable hy]
  refine pairedSampleError (roundTotal good (t := t) places coord Y lift)
    (fun j => radixEval r (fun i => gaussianDigit r (u i) (v i)) 2
      (networkPower t weights entries (slicePosition H m N s t (streamEntries _ _ _ j)))) ?_
  intro j
  let x := slicePosition H m N s t (streamEntries _ _ _ j)
  have hval : roundTotal good (t := t) places coord Y lift j =
      eval₂ (Int.castRingHom ℂ) z (networkPower t weights entries x) := by
    change _ = eval₂Hom (Int.castRingHom ℂ) z (∑ k, weights k * ∏ i, entries k (x i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_prod]
    have hw' : eval₂Hom (Int.castRingHom ℂ) z (weights k) = _ := hw k
    rw [hw']
    by_cases hk : good k.1.val k.2.1 k.2.2
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (he k (x i) hk).symm
    · simp [roundWeight, hk]
  rw [hval]
  refine (networkSensitivity t d r u v weights entries x z B ε hB hε hz herr (hd x)).trans ?_
  exact mul_le_mul_of_nonneg_right (hmass x) (by have := zero_le_one.trans hB; positivity)

set_option maxHeartbeats 2500000 in
private theorem roundMaskedNetwork
    (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → L → F)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (z : σ → ℂ)
    (mask : σ → Option Bool) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (weights : ↥places × L × (F →ₐ[ℚ] ℂ) → MvPolynomial σ ℤ)
    (entries : ↥places × L × (F →ₐ[ℚ] ℂ) → SliceSlot H m N s → MvPolynomial σ ℤ)
    (hw : ∀ k, eval₂ (Int.castRingHom ℂ) z (weights k) = roundWeight (good k.1.val k.2.1) (lift k.1.val k.2.1) k.2.2)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) j, good k.1.val k.2.1 k.2.2 → eval₂ (Int.castRingHom ℂ) z (entries k j) =
      coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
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
      ∃ p : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base)) :
    ∃ digitsRe digitsIm : σ → Fin (2*r+1) → ℤ,
      ∃ p : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base) ∧
    (∀ j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t,
      let Q := shiftedNetwork (networkPower t weights entries
        (slicePosition H m N s t (streamEntries _ _ _ j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass * (2 * (2 * (r : ℝ) + 1))^degree) ∧
    ‖(∑ v ∈ places, ∑ i : L,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (good v i),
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
  · refine roundEvaluation good places coord Y lift stable hy z weights entries hw he
      degree r u v B (2 / (2 : ℝ)^r) mass hB (by positivity) hz ?_ hd hmass
    intro i
    simpa only [radixEval, MvPolynomial.eval₂Hom_X'] using herr i


set_option maxHeartbeats 2500000 in
private theorem roundMaskedPath {I : Type} [Fintype I] {steps : ℕ}
    (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (lift : V → L → F)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (a b : ↥places × L × (F →ₐ[ℚ] ℂ) → SliceSlot H m N s → I → σ)
    (l g : ↥places × L × (F →ₐ[ℚ] ℂ) → SliceSlot H m N s → I → Fin steps → σ)
    (z : σ → ℂ)
    (mask : σ → Option Bool) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) j, good k.1.val k.2.1 k.2.2 → (∑ i, z (a k j i) * z (b k j i) *
      ∏ h, z (l k j i h) * z (g k j i h)) =
      coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (valid : ∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (good v i),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2)))
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Systems : Type}
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) :
    let degree := 1 + t * (2 + 2*steps)
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card I : ℝ)^t
    let weights := pathWeight (T := ↥places × L × (F →ₐ[ℚ] ℂ)) σ
    let entries := pathEntry a b l g
    (∀ digitsRe digitsIm : (↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ,
      (∀ i j, (digitsRe i j).natAbs < 2 ∧ (digitsIm i j).natAbs < 2) →
      (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
        radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) y
          (MvPolynomial.X (Sum.inr i)) = if b then 1 else 0) →
      ∃ p : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base)) →
    ∃ digitsRe digitsIm : (↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ,
      ∃ p : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base) ∧
    (∀ j : StationStreams (m*s) (Fintype.card (sliceData H m N s)) t,
      let Q := shiftedNetwork (networkPower t weights entries
        (slicePosition H m N s t (streamEntries _ _ _ j))) degree r
        (fun i => gaussianDigit r (digitsRe i) (digitsIm i))
      (∑ i ∈ Q.support, ‖Q.coeff i‖) ≤ mass * (2 * (2 * (r : ℝ) + 1))^degree) ∧
    ‖(∑ v ∈ places, ∑ i : L,
      (WithLp.toLp 2 (fun j =>
        (∑ τ ∈ Finset.univ.filter (good v i),
          τ (lift v i) • sampleTensorFrob coord t (Y v i τ))
            ((sliceStreams H m N s t).symm j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))) -
      traceVector (fun j =>
        let w := radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) 2
          (networkPower t weights entries (slicePosition H m N s t (streamEntries _ _ _ j)))
        (w + star w).re)‖ ≤
      Real.sqrt (Fintype.card (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t)) *
        (2 * (mass * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree))) := by
  intro degree mass weights entries degen
  let w := fun k : ↥places × L × (F →ₐ[ℚ] ℂ) => roundWeight (good k.1.val k.2.1) (lift k.1.val k.2.1) k.2.2
  have h (k : ↥places × L × (F →ₐ[ℚ] ℂ)) :
      ‖w k‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2)) := by
    by_cases hk : good k.1.val k.2.1 k.2.2
    · have hv := valid k.1.val k.1.property k.2.1 k.2.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      simp only [w, roundWeight, ite_eq_left hk, norm_div, Complex.norm_two]
      exact (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans hv
    · simp only [w, roundWeight, ite_eq_right hk, norm_zero]
      positivity
  let msk := Sum.elim (fun _ : ↥places × L × (F →ₐ[ℚ] ℂ) => none) mask
  have hmsk : ∀ i b, msk i = some b → Sum.elim w z i = if b then 1 else 0 := by
    rintro (k|i) b hb
    · cases hb
    · exact hm i b hb
  refine roundMaskedNetwork good places coord Y lift stable hy (Sum.elim w z) msk hmsk
    weights entries (pathWeight_eval w z) ?_ degree r B mass hB ?_ ?_
    (pathEntry_degree t a b l g) ?_ φ diam base (fun u v h₁ h₂ => degen u v h₁ (fun i => h₂ (Sum.inr i)))
  · intro k j hk
    exact (pathEntry_eval a b l g w z k j).trans (he k j hk)
  · rintro (k|i)
    · exact (add_le_add (h k) le_rfl).trans hw
    · exact hz i
  · rintro (k|i)
    · exact (h k).trans hw'
    · exact hr i
  · intro x Q
    simp only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact networkPolynomial_mass (t := t) (fun k => Sum.inl k)
      (fun k j i => Sum.inr (a k (x j) i)) (fun k j i => Sum.inr (b k (x j) i))
      (fun k j i h => Sum.inr (l k (x j) i h))
      (fun k j i h => Sum.inr (g k (x j) i h))


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem roundActualNetwork {I : Type} [Fintype I] {steps : ℕ}
    (good : V → L → (F →ₐ[ℚ] ℂ) → Prop) [∀ v i, DecidablePred (good v i)]
    (places : Finset V)
    (coord : (sliceWords m s × sliceEndpoint H m N s) →
      sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (Y : V → L → (F →ₐ[ℚ] ℂ) → E)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ → ∀ a b,
      coord a b (Y v i (conjEmbedding τ)) =
        star (coord a b (Y v i τ)))
    (a b : ↥places × L × (F →ₐ[ℚ] ℂ) → SliceSlot H m N s → I → σ)
    (l g : ↥places × L × (F →ₐ[ℚ] ℂ) → SliceSlot H m N s → I → Fin steps → σ)
    (z : σ → ℂ)
    (mask : σ → Option Bool) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (he : ∀ (k : ↥places × L × (F →ₐ[ℚ] ℂ)) j, good k.1.val k.2.1 k.2.2 → (∑ i, z (a k j i) * z (b k j i) *
      ∏ h, z (l k j i h) * z (g k j i h)) =
      coord j.1 j.2 (Y k.1.val k.2.1 k.2.2))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Systems : Type}
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) :
    let degree := 1 + t * (2 + 2*steps)
    let mass := (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) : ℝ) * (Fintype.card I : ℝ)^t
    let entries := pathEntry a b l g
    (∀ digitsRe digitsIm : (↥places × L × (F →ₐ[ℚ] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ,
      (∀ i j, (digitsRe i j).natAbs < 2 ∧ (digitsIm i j).natAbs < 2) →
      (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
        radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) y
          (MvPolynomial.X (Sum.inr i)) = if b then 1 else 0) →
      ∃ p : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → SliceSlot H m N s → Polynomial ℂ, ∃ e : PairedIndex r degree (↥places × L × (F →ₐ[ℚ] ℂ)) → ℕ,
    (∀ k i, (p k i).natDegree ≤ e k) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j)) ∧
    (∀ k : Fin (2*r*degree+1) × (↥places × L × (F →ₐ[ℚ] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (digitsRe i) (digitsIm i)) (radixNode k.1) (entries k.2 j))) ∧
    (∀ b k, ∀ z : ℂ, z ≠ 0 →
      diam * (log (φ b (fun j => ∏ i, (p k (slicePosition H m N s t ((groupLegs (m*s) (Fintype.card (sliceData H m N s)) t).symm j) i)).eval z)) /
        log 2) ≤ base)) →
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
  intro degree mass entries degen lift valid
  let weights := pathWeight (T := ↥places × L × (F →ₐ[ℚ] ℂ)) σ
  obtain ⟨u,v,p,e,hp,hz₀,hstar,hmain,hcoeff,happrox⟩ :=
    roundMaskedPath (t := t) good places coord Y lift stable hy a b l g z mask hm he r B scale radius β γ
      hB valid hz hr hw hw' φ diam base degen
  refine ⟨u,v,weights,entries,p,e,slicePosition H m N s t,pathEntry_degree t a b l g,
    hp,hz₀,hstar,hmain,hcoeff,?_⟩
  simp only [actualSampleSum] at happrox
  exact happrox

end Q484.TraceFull

