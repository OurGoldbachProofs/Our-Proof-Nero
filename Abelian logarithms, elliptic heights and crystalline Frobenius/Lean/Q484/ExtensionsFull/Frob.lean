import Q484.ExtensionsFull.Trace
import Q484.Criterion.CorrectedFrob
import Q484.TraceFull.OriginalFrob

namespace Q484.ExtensionsFull
open Q484.Tensor Q484.Smooth Q484.Criterion Q484.Quant Q484.TraceFull Q484.Spectral
noncomputable section
variable {H m N s : ℕ}

def sliceRead (H m N s : ℕ) (i : sliceWords m s × sliceEndpoint H m N s)
    (j : sliceEndpoint H m N s) : EuclideanSpace ℂ (ReadIndex H m N s) →L[ℂ] ℂ :=
  EuclideanSpace.proj ((sliceCoords H m N s).symm (i.1,i.2,j))

def sliceVector (Y : SliceArray H m N s ℂ) : EuclideanSpace ℂ (ReadIndex H m N s) :=
  WithLp.toLp 2 (readMatrix Y)

theorem sliceRead_apply (Y : SliceArray H m N s ℂ) (i : sliceWords m s × sliceEndpoint H m N s)
    (j : sliceEndpoint H m N s) : sliceRead H m N s i j (sliceVector Y) = Y i j := by
  change readMatrix Y ((sliceCoords H m N s).symm (i.1,i.2,j)) = _
  simp only [readMatrix, Equiv.apply_symm_apply, Prod.mk.eta]

theorem stationRead_sliceRead (u : Row m s) (v : Col H m N s)
    (X : EuclideanSpace ℂ (ReadIndex H m N s)) :
    stationRead (sliceRead H m N s) u v X = X (u,v) := by
  change X ((sliceCoords H m N s).symm (sliceCoords H m N s (u,v))) = _
  rw [Equiv.symm_apply_apply]

theorem stationRead_sliceRead_norm (u : Row m s) (v : Col H m N s) :
    ‖stationRead (sliceRead H m N s) u v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [stationRead_sliceRead, one_mul]
  exact original_coordinate X (u,v)

theorem sliceVector_error (X Y : SliceArray H m N s ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ∀ i j, ‖X i j - Y i j‖ ≤ ε) :
    ‖sliceVector X - sliceVector Y‖ ≤ Real.sqrt (Fintype.card (ReadIndex H m N s)) * ε := by
  apply corrected_frob_bound _ _ hε
  intro j
  let x := sliceCoords H m N s j
  exact he (x.1,x.2.1) x.2.2

end
end Q484.ExtensionsFull
