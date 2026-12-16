import Q484.HeightGrid.SamplesNormalized

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Matrix
noncomputable section
variable {I J : Type}

def normalizeLabels (n : ℂ) (hn : n ≠ 0) :
    PeriodLabels I J (Fin 2 ⊕ Fin 2) ≃ₗ[ℂ] PeriodLabels I J (Fin 2 ⊕ Fin 2) where
  toFun u := (u.1, (-1 / n) • u.2.1, (-1 / n) • u.2.2.1, u.2.2.2)
  invFun u := (u.1, (-n) • u.2.1, (-n) • u.2.2.1, u.2.2.2)
  left_inv := by
    intro u
    have h : -n * (-1 / n) = 1 := by field_simp
    simp only [smul_smul, h, one_smul]
  right_inv := by
    intro u
    have h : (-1 / n) * -n = 1 := by field_simp
    simp only [smul_smul, h, one_smul]
  map_add' := by
    intro u v
    simp [smul_add]
  map_smul' := by
    intro c u
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact smul_comm (-1 / n) c u.2.1
    · exact smul_comm (-1 / n) c u.2.2.1

def normalizedEquiv (n : ℂ) (hn : n ≠ 0) :
    PeriodLabels I J (Fin 2 ⊕ Fin 2) ≃ₗ[ℂ] (Col I J → ℂ) :=
  (normalizeLabels n hn).trans periodColumns

theorem normalizedEquiv_apply (n : ℂ) (hn : n ≠ 0) (ξ : PeriodLabels I J (Fin 2 ⊕ Fin 2)) :
    normalizedEquiv n hn ξ = normalizedColumns n ξ := by
  funext i
  cases i with
  | log i a => fin_cases a <;> rfl
  | _ => rfl

variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype J] [DecidableEq J]
  (row col : J → I) (z : MarkParam I J → ℂ) (n : ℂ) (hn : n ≠ 0)
  (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
  (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))

def markedIncrementMatrix : Matrix (Col I J) (Col I J) ℂ :=
  LinearMap.toMatrix' ((normalizedEquiv n hn).symm.trans
    ((markedSampleShear row col z n).trans
      ((labelPeriodFrame Ω U.det hτ).symm.trans (normalizedEquiv n hn)))).toLinearMap

include hU in
theorem markedIncrementMatrix_eq :
    U.det • markedIncrementMatrix row col z n hn Ω U hτ =
      samplePeriodMatrix I J U * shearMatrix row col z := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨ξ,hξ⟩ := (normalizedEquiv (I := I) (J := J) n hn).surjective (Pi.single i 1)
  rw [← hξ, Matrix.smul_mulVec, markedIncrementMatrix, LinearMap.toMatrix'_mulVec]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [← map_smul, normalizedEquiv_apply, normalizedEquiv_apply]
  exact normalizedColumns_increment row col z n Ω U hτ hU hn ξ

theorem markedIncrementMatrix_unit :
    IsUnit (markedIncrementMatrix row col z n hn Ω U hτ) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [markedIncrementMatrix, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec] at h
  exact ((normalizedEquiv n hn).symm.trans
    ((markedSampleShear row col z n).trans
      ((labelPeriodFrame Ω U.det hτ).symm.trans (normalizedEquiv n hn)))).injective h

theorem markedIncrementMatrix_inverse (x : Col I J → ℂ) :
    (markedIncrementMatrix row col z n hn Ω U hτ)⁻¹ *ᵥ x =
      normalizedEquiv n hn ((markedSampleShear row col z n).symm
        (labelPeriodFrame Ω U.det hτ ((normalizedEquiv n hn).symm x))) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr (markedIncrementMatrix_unit row col z n hn Ω U hτ)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (markedIncrementMatrix_unit row col z n hn Ω U hτ)),
    Matrix.one_mulVec, markedIncrementMatrix, LinearMap.toMatrix'_mulVec]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

end
end Q484.HeightGrid


