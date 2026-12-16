import Q484.HeightGrid.Samples
import Q484.HeightGrid.SamplesCols

namespace Q484.Height
open Q484.Crystal Matrix
noncomputable section
variable {I J : Type*}

def periodPair (v : ℂ × ℂ) (a : Fin 2) : ℂ := if a = 0 then v.1 else v.2

/-- The moving and fixed copies each supply two pure columns. -/
def periodColumns :
    PeriodLabels I J (Fin 2 ⊕ Fin 2) ≃ₗ[ℂ] (Col I J → ℂ) where
  toFun u t := match t with
    | .scalar => u.1
    | .log i a => periodPair (u.2.1 i) a
    | .center j => u.2.2.1 j
    | .moving a b => periodPair (u.2.2.2 (.inl b)) a
    | .fixed a b => periodPair (u.2.2.2 (.inr b)) a
  invFun x := (x .scalar, fun i => (x (.log i 0), x (.log i 1)),
    fun j => x (.center j), Sum.elim
      (fun b => (x (.moving 0 b), x (.moving 1 b)))
      (fun b => (x (.fixed 0 b), x (.fixed 1 b))))
  left_inv := by
    intro u
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext k
    cases k <;> rfl
  right_inv := by
    intro x
    funext t
    cases t with
    | scalar => rfl
    | center j => rfl
    | log i a => fin_cases a <;> rfl
    | moving a b => fin_cases a <;> rfl
    | fixed a b => fin_cases a <;> rfl
  map_add' := by
    intro x y
    funext t
    cases t with
    | scalar => rfl
    | center j => rfl
    | log i a => fin_cases a <;> rfl
    | moving a b => fin_cases a <;> rfl
    | fixed a b => fin_cases a <;> rfl
  map_smul' := by
    intro c x
    funext t
    cases t with
    | scalar => rfl
    | center j => rfl
    | log i a => fin_cases a <;> rfl
    | moving a b => fin_cases a <;> rfl
    | fixed a b => fin_cases a <;> rfl

variable [Fintype (Col I J)] [DecidableEq (Col I J)]
  (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
  (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))

include hU in
theorem periodColumns_comparison (u : PeriodLabels I J (Fin 2 ⊕ Fin 2)) :
    periodColumns (complexSampleComparison Ω U.det hτ u) =
      samplePeriodMatrix I J U *ᵥ periodColumns u := by
  rw [samplePeriodMatrix_apply, complexSampleComparison_apply]
  funext t
  cases t with
  | scalar => rfl
  | center j => rfl
  | log i a => exact congrFun (hU (u.2.1 i)).symm a
  | moving a b => exact congrFun (hU (u.2.2.2 (.inl b))).symm a
  | fixed a b => exact congrFun (hU (u.2.2.2 (.inr b))).symm a

include hU in
theorem periodColumns_increment (row : J → I) (n : ℂ) (l : I → ℂ × ℂ) (q χ g : J → ℂ)
    (ξ : PeriodLabels I J (Fin 2 ⊕ Fin 2)) :
    U.det • periodColumns ((complexSampleMatrix Ω U.det hτ row n l q χ g).symm ξ) =
      samplePeriodMatrix I J U *ᵥ periodColumns (sampleShear row n l q χ g ξ) := by
  rw [← map_smul, complexSample_increment, periodColumns_comparison Ω U hτ hU]

end
end Q484.Height

