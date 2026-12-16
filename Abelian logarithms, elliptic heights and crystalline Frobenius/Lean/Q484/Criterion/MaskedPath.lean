import Q484.Criterion.MaskedNetwork
import Q484.Criterion.NaturalWeight
import Q484.Criterion.PathEntry
import Q484.Criterion.PathMass

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H m N s t n : ℕ} {V ι σ : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2500000 in
theorem maskedPath {I : Type} [Fintype I] {steps : ℕ}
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
    (a b : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → SliceSlot H m N s → I → σ)
    (l g : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) → SliceSlot H m N s → I → Fin steps → σ)
    (z : σ → ℂ)
    (mask : σ → Option Bool) (hm : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (he : ∀ k j, (∑ i, z (a k j i) * z (b k j i) *
      ∏ h, z (l k j i h) * z (g k j i h)) =
      coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
    (r : ℕ) (B scale radius β γ : ℝ) (hB : 1 ≤ B)
    (valid : ∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2)))
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ B) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Systems : Type}
    (φ : Systems → (((i : ChainSites (m*s)) → siteBasis (m*s) (Fintype.card (sliceData H m N s)) t i) → ℂ) → ℝ)
    (diam base : ℝ) :
    let degree := 1 + t * (2 + 2*steps)
    let mass := (Fintype.card (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card I : ℝ)^t
    let weights := pathWeight (T := ↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) σ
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
    ∃ digitsRe digitsIm : (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ,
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
  intro degree mass weights entries degen
  let w := fun k : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) => k.2.2 (lift k.1.val k.2.1)
  have h := naturalWeight (L := L) places lift scale radius β γ valid
  let msk := Sum.elim (fun _ : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ) => none) mask
  have hmsk : ∀ i b, msk i = some b → Sum.elim w z i = if b then 1 else 0 := by
    rintro (k|i) b hb
    · cases hb
    · exact hm i b hb
  refine maskedNetwork imag himag places coord Y lift hy (Sum.elim w z) msk hmsk
    weights entries (pathWeight_eval w z) ?_ degree r B mass hB ?_ ?_
    (pathEntry_degree t a b l g) ?_ φ diam base (fun u v h₁ h₂ => degen u v h₁ (fun i => h₂ (Sum.inr i)))
  · intro k j
    exact (pathEntry_eval a b l g w z k j).trans (he k j)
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

end Q484.Criterion

