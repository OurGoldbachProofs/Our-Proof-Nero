import Q484.Readout.PairedCoordinates

namespace Q484.Readout
open Q484.Criterion
noncomputable section

variable {L F I J R : Type} [Field L] [Field F] [NumberField L] [NumberField F]
  [Algebra L F] [Algebra L ℂ]

/-- A finite sum of ordered products of logarithm entries. Coefficients
and selected entries may both depend on the prolongation. -/
def logTensorEntries {k : ℕ} (Y : (F →ₐ[L] ℂ) → R → ℂ)
    {D : Type} [Fintype D] (c : I → J → D → F)
    (entry : I → J → D → Fin k → R) (φ : F →ₐ[L] ℂ) (i : I) (j : J) : ℂ :=
  ∑ d, φ (c i j d) * ∏ r, Y φ (entry i j d r)

theorem logTensor_conj (imag : L) (hi : imag ^ 2 = -1)
    {k : ℕ} (Y : (F →ₐ[L] ℂ) → R → ℂ)
    {D : Type} [Fintype D] (c : I → J → D → F)
    (entry : I → J → D → Fin k → R) (φ : F →ₐ[L] ℂ) (i : I) (j : J) :
    pairCoord i j (pairedCoordinates (logTensorEntries Y c entry)
      (conjEmbedding (φ.restrictScalars ℚ))) =
      ∑ d, conjEmbedding (φ.restrictScalars ℚ) (c i j d) *
        ∏ r, star (Y φ (entry i j d r)) := by
  rw [pairCoord_conj imag hi]
  change star (pairedCoordinates (logTensorEntries Y c entry) (φ.restrictScalars ℚ) (i,j)) = _
  rw [pairedCoordinates_apply imag hi]
  simp only [logTensorEntries, star_sum, star_mul, star_prod, conjEmbedding_apply]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

theorem logTensor_error [Fintype I] [Fintype J] (imag : L) (hi : imag ^ 2 = -1)
    {k : ℕ} (Y : (F →ₐ[L] ℂ) → R → ℂ) (X : R → F)
    {D : Type} [Fintype D] (c : I → J → D → F)
    (entry : I → J → D → Fin k → R) {err : ℝ} (herr : 0 ≤ err)
    (h : ∀ (φ : F →ₐ[L] ℂ) i j, (∑ d, ‖φ (c i j d)‖ *
      ‖(∏ r, φ (X (entry i j d r))) - ∏ r, Y φ (entry i j d r)‖) ≤ err)
    (τ : F →ₐ[ℚ] ℂ) (hτ : pairedProlongation L τ) :
    ‖embeddedCoordinates (fun i j => ∑ d, c i j d * ∏ r, X (entry i j d r)) τ -
      pairedCoordinates (logTensorEntries Y c entry) τ‖ ≤ err := by
  refine pairCoord_error imag hi _ _ herr ?_ τ hτ
  intro φ i j
  simp only [logTensorEntries, map_sum, map_mul, map_prod, ← Finset.sum_sub_distrib,
    ← mul_sub]
  exact (norm_sum_le _ _).trans (by simpa only [norm_mul] using h φ i j)

end
end Q484.Readout
