import Q484.Quant.ActualNetworkPhysical
import Q484.Criterion.LabelledChain
import Q484.Criterion.PhysicalChain

namespace Q484.Quant
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t n : ℕ} {V ι : Type} [Fintype ι] [DecidableEq ι]


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem actualLabelledNetwork {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {A ρ : ℕ}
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
    (c : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ → Fin 2 → Fin A → Matrix J J ℂ)
    (P : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ → Fin 2 → Matrix (Fin A × (I × J)) (Fin ρ) ℂ)
    (Q : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × J)) ℂ)
    (R : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → Matrix (Fin A × (I × J)) (EndIndex (m*s) (Fintype.card (sliceData H m N s))) ℂ)
    (left : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) (Fin A × (I × J)) ℂ)
    (hc : ∀ k j b h i l, EntryRange r B (c k j b h i l))
    (hp : ∀ k j b i l, EntryRange r B (P k j b i l))
    (hq : ∀ k j b i l, EntryRange r B (Q k j b i l))
    (hright : ∀ k i l, EntryRange r B (R k i l))
    (hleft : ∀ k i l, EntryRange r B (left k i l))
    (he : ∀ k (j : SliceSlot H m N s),
      (left k * gaugeProduct (fun i => assignedBlocks (repeatedInput I
        (c k i (chainLetter (sliceWord H m N s j) i))) +
        P k i (chainLetter (sliceWord H m N s j) i) * Q k i (chainLetter (sliceWord H m N s j) i))
        (m*s) * R k) (sliceOutput H m N s j) (sliceInput H m N s j) =
        coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (hpad : 1 + 2 / (2 : ℝ)^r ≤ B)
    (repeatCount : ℕ) (hrep : 0 < repeatCount)
    (χ : Systems → ∀ n : ℕ, ((∀ i, Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (mult : ∀ b n T, χ b n (sitePower n T) = (φ b T) ^ n)
    (ψ : Systems → ∀ n : ℕ, ((∀ i, Fin (n * (t*(m*s)*((repeatCount-1)^2)) + 1) × (Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i)) → ℂ) → ℝ)
    (mono : ∀ b n (A : ∀ i, Matrix (Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i)
      (Fin (n * (t*(m*s)*((repeatCount-1)^2)) + 1) × (Fin n → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i)) ℂ) V, χ b n (contractSites A V) ≤ ψ b n V)
    (add : ∀ b n U, ψ b n (blockTensor U) = ∑ j, χ b n (U j))
    (nonneg : ∀ b n T, 0 ≤ χ b n T)
    (scalar : ∀ b n (c : ℂ) T, χ b n (c • T) ≤ χ b n T)
    (bound : ∀ b (U : (Fin (m*s) → Fin 2) → ℕ →
        Matrix (Fin (packingBound A repeatCount (m*s)) × J) (Fin (packingBound A repeatCount (m*s)) × J) ℂ)
      (D : (Fin (m*s) → Fin 2) → ℕ → Matrix (gaugeRepeatState I J A repeatCount (m*s)) (gaugeRepeatState I J A repeatCount (m*s)) ℂ)
      (R' : Matrix (gaugeRepeatState I J A repeatCount (m*s)) (EndIndex (m*s) (Fintype.card (sliceData H m N s))) ℂ)
      (L' : Matrix (EndIndex (m*s) (Fintype.card (sliceData H m N s))) (gaugeRepeatState I J A repeatCount (m*s)) ℂ),
      (∀ (i : Fin (m*s)) (w w' : Fin (m*s) → Fin 2), w i = w' i →
        U w i.val = U w' i.val ∧ D w i.val = D w' i.val) →
      (∀ w (i : Fin (m*s)), (D w i.val).rank ≤ ρ) →
      φ b (chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin repeatCount × I) (Fin repeatCount × I) ℂ)
        (U w j) + D w j) R' L') ≤ exp (base * log 2 / diam)) :
    let degree := 1 + t * (2 + 2*(m*s))
    let mass := (Fintype.card (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card (StationPath (m*s) (Fin A × (I × J)) ((Fin A × (I × J)) ⊕ Fin ρ)) : ℝ)^t
    ∀ lift : V → (ι → Fin n) → F,
      (∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) →
    ∃ (digitsRe digitsIm : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ EntryLabels Unit r B → Fin (2*r+1) → ℤ)
      (w : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → MvPolynomial ((↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ EntryLabels Unit r B) ℤ)
      (d : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) → SliceSlot H m N s → MvPolynomial ((↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ EntryLabels Unit r B) ℤ),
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
  obtain ⟨blocks,rows,cols,rightEnd,leftEnd,repr,estimate⟩ :=
    labelledChain t repeatCount r B hpad (fun _ : Unit => c) (fun _ => P) (fun _ => Q)
      (fun _ => R) (fun _ => left) (fun _ => hc) (fun _ => hp) (fun _ => hq)
      (fun _ => hright) (fun _ => hleft)
  obtain ⟨z,hm,hz,hr,hrepr⟩ := repr ()
  refine actualPhysicalNetwork imag himag places coord Y hy r B scale radius β γ hB
    hw hw' φ diam base ha hb hn entryMask (.inl false) (.inl true) rfl rfl
    blocks rows cols rightEnd leftEnd z hm hz hr ?_ ?_
  · intro k j
    rw [hrepr k (sliceWord H m N s j)]
    exact he k j
  · intro b k w hmask
    exact estimate k w hmask hrep diam base ha hb (φ b) (hn b) (χ b) (ψ b)
      (mult b) (mono b) (add b) (nonneg b) (scalar b) (bound b)

end Q484.Quant

