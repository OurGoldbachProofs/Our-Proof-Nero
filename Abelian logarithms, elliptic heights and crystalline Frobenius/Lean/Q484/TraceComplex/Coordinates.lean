import Q484.ExtensionsFull.Frob

namespace Q484.TraceComplex
open Q484.ExtensionsFull Q484.Criterion Q484.Quant Q484.Tensor

variable {n m N ℓ : ℕ}

theorem station_entry_error {F : Type} [Field F] [Algebra ℚ F]
    (M : SliceArray n m N ℓ F) (σ : F →ₐ[ℚ] ℂ) (Y : SliceArray n m N ℓ ℂ)
    {ε : ℝ} (he : ∀ a b, ‖σ (M a b) - Y a b‖ ≤ ε) :
    ∀ i j, ‖σ (readMatrix M (i,j)) -
      stationRead (sliceRead n m N ℓ) i j (sliceVector Y)‖ ≤ ε := by
  intro i j
  rw [stationRead_sliceRead]
  let x := sliceCoords n m N ℓ (i,j)
  exact he (x.1,x.2.1) x.2.2

theorem station_tensor_apply (Y : SliceArray n m N ℓ ℂ) (t : ℕ)
    (r : Fin t → Row m ℓ) (c : Fin t → Col n m N ℓ) :
    sampleTensorFrob (stationRead (sliceRead n m N ℓ)) t (sliceVector Y) (r,c) =
      ∏ k : Fin t, readMatrix Y (r k,c k) := by
  change (∏ k : Fin t, stationRead (sliceRead n m N ℓ) (r k) (c k) (sliceVector Y)) = _
  simp only [stationRead_sliceRead]
  rfl

theorem station_tensor_embed {F : Type} [Field F] [Algebra ℚ F]
    (M : SliceArray n m N ℓ F) (σ : F →ₐ[ℚ] ℂ) (t : ℕ)
    (r : Fin t → Row m ℓ) (c : Fin t → Col n m N ℓ) :
    sampleTensorFrob (stationRead (sliceRead n m N ℓ)) t (sliceVector (M.map σ)) (r,c) =
      σ (∏ k : Fin t, readMatrix M (r k,c k)) := by
  rw [station_tensor_apply, map_prod]
  rfl

end Q484.TraceComplex
