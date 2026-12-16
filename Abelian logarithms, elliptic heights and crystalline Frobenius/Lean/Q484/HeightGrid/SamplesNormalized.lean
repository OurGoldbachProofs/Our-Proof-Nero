import Q484.HeightGrid.SamplesBridge
import Q484.HeightGrid.Shear

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Matrix
noncomputable section
variable {I J : Type}

def normalizedColumns (n : ℂ) (ξ : PeriodLabels I J (Fin 2 ⊕ Fin 2)) : Col I J → ℂ
  | .scalar => ξ.1
  | .log i a => (-1 / n) * periodPair (ξ.2.1 i) a
  | .center j => (-1 / n) * ξ.2.2.1 j
  | .moving a b => periodPair (ξ.2.2.2 (.inl b)) a
  | .fixed a b => periodPair (ξ.2.2.2 (.inr b)) a

variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype J] [DecidableEq J]
  (row col : J → I) (z : MarkParam I J → ℂ) (n : ℂ)

def markedSampleShear : PeriodLabels I J (Fin 2 ⊕ Fin 2) ≃ₗ[ℂ]
    PeriodLabels I J (Fin 2 ⊕ Fin 2) :=
  sampleShear row n (fun i => (z (.inl (.inl (i,0))), z (.inl (.inl (i,1)))))
    (fun j => z (.inl (.inl (col j,0)))) (fun j => z (.inr (col j)))
    (fun j => z (.inl (.inr j)))

theorem normalizedColumns_shear (hn : n ≠ 0) (ξ : PeriodLabels I J (Fin 2 ⊕ Fin 2)) :
    normalizedColumns n (markedSampleShear row col z n ξ) =
      shearMatrix row col z *ᵥ normalizedColumns n ξ := by
  rw [shearMatrix, LinearMap.toMatrix'_mulVec]
  funext i
  change _ = cross row col z Finset.univ (normalizedColumns n ξ) i +
    shift z i * normalizedColumns n ξ .scalar
  cases i with
  | log i a =>
    fin_cases a <;> simp [cross, shift, normalizedColumns, markedSampleShear,
      sampleShear, periodPair] <;> field_simp <;> ring
  | center j =>
    simp [cross, shift, normalizedColumns, markedSampleShear, sampleShear, periodPair]
    field_simp
    ring
  | _ => simp [cross, shift, normalizedColumns, markedSampleShear, sampleShear]

variable (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
  (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))

include hU in
theorem normalizedColumns_comparison (ξ : PeriodLabels I J (Fin 2 ⊕ Fin 2)) :
    normalizedColumns n (complexSampleComparison Ω U.det hτ ξ) =
      samplePeriodMatrix I J U *ᵥ normalizedColumns n ξ := by
  rw [samplePeriodMatrix_apply, complexSampleComparison_apply]
  funext t
  cases t with
  | scalar => rfl
  | center j => rfl
  | log i a =>
    change (-1 / n) * periodPair (U.det • Ω.symm (ξ.2.1 i)) a =
      (U *ᵥ ((-1 / n) • periodPair (ξ.2.1 i))) a
    rw [Matrix.mulVec_smul, hU]
    rfl
  | moving a b => exact congrFun (hU (ξ.2.2.2 (.inl b))).symm a
  | fixed a b => exact congrFun (hU (ξ.2.2.2 (.inr b))).symm a

include hU in
theorem normalizedColumns_increment (hn : n ≠ 0) (ξ : PeriodLabels I J (Fin 2 ⊕ Fin 2)) :
    normalizedColumns n (U.det • (labelPeriodFrame Ω U.det hτ).symm
      (markedSampleShear row col z n ξ)) =
    (samplePeriodMatrix I J U * shearMatrix row col z) *ᵥ normalizedColumns n ξ := by
  change normalizedColumns n (complexSampleComparison Ω U.det hτ
    (markedSampleShear row col z n ξ)) = _
  rw [normalizedColumns_comparison n Ω U hτ hU, normalizedColumns_shear row col z n hn,
    Matrix.mulVec_mulVec]

end
end Q484.HeightGrid
