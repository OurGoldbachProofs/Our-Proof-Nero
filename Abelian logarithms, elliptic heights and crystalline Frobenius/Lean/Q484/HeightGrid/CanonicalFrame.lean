import Q484.HeightGrid.SamplesBridge

namespace Q484.HeightGrid
open Q484.Height Matrix
noncomputable section

def pairEquiv : (ℂ × ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := periodPair
  invFun x := (x 0,x 1)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

set_option maxHeartbeats 2400000 in
theorem exists_frame (U : Matrix (Fin 2) (Fin 2) ℂ) (h : U.det ≠ 0) :
    ∃ Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ),
      ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v) := by
  let M := U.det⁻¹ • U
  have hm : IsUnit M.det := by
    unfold M
    rw [Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero h))).mul (isUnit_iff_ne_zero.mpr h)
  have hinj : Function.Injective M.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hm)
  let A := LinearEquiv.ofBijective M.mulVecLin
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨(pairEquiv.trans (A.trans pairEquiv.symm)).symm, ?_⟩
  intro v
  change U *ᵥ pairEquiv v = pairEquiv (U.det • pairEquiv.symm (A (pairEquiv v)))
  rw [map_smul, LinearEquiv.apply_symm_apply]
  change U *ᵥ pairEquiv v = U.det • ((U.det⁻¹ • U) *ᵥ pairEquiv v)
  rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ h, one_smul]

def canonicalFrame (U : Matrix (Fin 2) (Fin 2) ℂ) (h : U.det ≠ 0) :=
  (exists_frame U h).choose

end
end Q484.HeightGrid


