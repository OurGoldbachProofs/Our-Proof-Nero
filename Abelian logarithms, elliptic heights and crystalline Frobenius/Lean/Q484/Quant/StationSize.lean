import Q484.Quant.LocalStationRead
import Q484.Criterion.OriginalApprox

namespace Q484.Quant
open NumberField Q484.Smooth Q484.Tensor Q484.Criterion Q484.Readout
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {height rows sizeN window : ℕ}

theorem station_size_entry (copies : ℕ)
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F)
    {M : ℝ} (σ : F →ₐ[ℚ] ℂ) (h : ∀ i j, ‖σ (endpoint i j)‖ ≤ M)
    (j : StationStreams (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies) :
    ‖σ (stationTensor copies endpoint j)‖ ≤ M ^ copies := by
  rw [stationTensor_reindex]
  simp only [pathTensor, Matrix.of_apply, map_prod, norm_prod]
  rw [show M ^ copies = ∏ _ : Fin copies, M by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)

/-- The Frobenius size used in station_select, including empty stream
types and the zeroth tensor power. -/
theorem station_size (copies : ℕ)
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F)
    {M : ℝ} (h : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (endpoint i j)‖ ≤ M) :
    ∀ σ, ‖embeddedArray (stationTensor copies endpoint) σ‖ ≤
      Real.sqrt (Fintype.card (StationStreams (rows*window)
        (Fintype.card (sliceData height rows sizeN window)) copies)) * M ^ copies := by
  intro σ
  let J := StationStreams (rows*window) (Fintype.card (sliceData height rows sizeN window)) copies
  have he (j : J) : ‖embeddedArray (stationTensor copies endpoint) σ j‖ ≤ M ^ copies :=
    station_size_entry copies endpoint σ (h σ) j
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ j : J, ‖embeddedArray (stationTensor copies endpoint) σ j‖ ^ 2) ≤
    Real.sqrt (Fintype.card J) * M ^ copies
  cases isEmpty_or_nonempty J with
  | inl hempty =>
    let _ := hempty
    simp
  | inr hne =>
    obtain ⟨j⟩ := hne
    have hm := (norm_nonneg _).trans (he j)
    rw [← Real.sqrt_sq hm, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : J, (M ^ copies) ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (he x) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Q484.Quant
