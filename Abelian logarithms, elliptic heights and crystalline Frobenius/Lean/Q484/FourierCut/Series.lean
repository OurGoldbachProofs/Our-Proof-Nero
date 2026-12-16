import Mathlib

namespace Q484.FourierCut

open UnitAddTorus

variable {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}

/-- Pointwise Fourier inversion on the torus, including on every translated slice. -/
theorem hasSum_series (hf : Continuous f) (h : Summable (mFourierCoeff f))
    (x : UnitAddTorus d) :
    HasSum (fun n ↦ mFourierCoeff f n * mFourier n x) (f x) := by
  exact hasSum_mFourier_series_apply_of_summable (f := ⟨f, hf⟩) h x

/-- A summable coefficient majorant suffices to recover the original value. -/
theorem hasSum_series_of_bound (hf : Continuous f) {b : (d → ℤ) → ℝ}
    (hb : Summable b) (h : ∀ n, ‖mFourierCoeff f n‖ ≤ b n)
    (x : UnitAddTorus d) :
    HasSum (fun n ↦ mFourierCoeff f n * mFourier n x) (f x) :=
  hasSum_series hf (hb.of_norm_bounded h) x

end Q484.FourierCut
