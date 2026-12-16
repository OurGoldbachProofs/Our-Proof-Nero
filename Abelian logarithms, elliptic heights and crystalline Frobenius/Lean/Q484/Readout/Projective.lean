import Q484.Readout.Shear

namespace Q484.Readout

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {τ c : K} {U : Matrix ι ι K} {z z' : ι → K}

/-- L1319–1324. The nonzero fixed coordinate determines the projective scalar. -/
theorem periodVector_projective_injective (hτ : τ ≠ 0) (hU : IsUnit U.det)
    (h : periodVector τ U z = c • periodVector τ U z') : z = z' := by
  have hc : τ = c * τ := congrFun h (.inl ())
  have hc1 : c = 1 := mul_right_cancel₀ hτ (hc.symm.trans (one_mul τ).symm)
  rw [hc1, one_smul] at h
  have hv : U *ᵥ z = U *ᵥ z' := by
    funext i
    apply neg_injective
    exact congrFun h (.inr (.inl i))
  have ha := congrArg (fun v => U.adjugate *ᵥ v) hv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at ha
  funext i
  exact mul_left_cancel₀ hU.ne_zero (congrFun ha i)

theorem periodVector_projective_nonconstant [Nonempty ι] (hτ : τ ≠ 0)
    (hU : IsUnit U.det) :
    ∃ z z' : ι → K, ∀ c : K, periodVector τ U z ≠ c • periodVector τ U z' := by
  refine ⟨0, 1, fun c h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact zero_ne_one (α := K) (congrFun (periodVector_projective_injective hτ hU h) i)

end Q484.Readout
