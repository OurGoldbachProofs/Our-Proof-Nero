import Mathlib

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k A : Type*} [NontriviallyNormedField k] [CharZero k] [NormedRing A]
  [NormedAlgebra k A] [CompleteSpace A]

theorem exp_strict (hr : 0 < (expSeries k A).radius) :
    HasStrictFDerivAt exp ((ContinuousLinearEquiv.refl k A) : A →L[k] A) (0 : A) :=
  hasStrictFDerivAt_exp_zero_of_radius_pos hr

noncomputable def matrixLog (hr : 0 < (expSeries k A).radius) : A → A :=
  (exp_strict hr).localInverse exp (ContinuousLinearEquiv.refl k A) 0

theorem matrixLog_exp (hr : 0 < (expSeries k A).radius) :
    ∀ᶠ X in 𝓝 (0 : A), matrixLog hr (exp X) = X :=
  (exp_strict hr).eventually_left_inverse

theorem exp_matrixLog (hr : 0 < (expSeries k A).radius) :
    ∀ᶠ X in 𝓝 (1 : A), exp (matrixLog hr X) = X := by
  simpa only [exp_zero, matrixLog] using (exp_strict hr).eventually_right_inverse

@[simp] theorem matrixLog_one (hr : 0 < (expSeries k A).radius) :
    matrixLog hr 1 = 0 := by
  simpa only [exp_zero] using (matrixLog_exp hr).self_of_nhds

theorem matrixLog_strict (hr : 0 < (expSeries k A).radius) :
    HasStrictFDerivAt (matrixLog hr) (1 : A →L[k] A) (1 : A) := by
  have h := (exp_strict hr).to_localInverse
  rw [exp_zero] at h
  exact h

theorem matrixLog_tendsto (hr : 0 < (expSeries k A).radius) :
    Tendsto (matrixLog hr) (𝓝 (1 : A)) (𝓝 0) := by
  simpa using (matrixLog_strict hr).continuousAt.tendsto

end Q473Plus.Cad
