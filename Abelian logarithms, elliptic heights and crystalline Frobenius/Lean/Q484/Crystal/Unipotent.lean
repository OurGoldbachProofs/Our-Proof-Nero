import Mathlib

namespace Q484.Crystal

variable {K : Type*} [Field K]

def upperShear (t : K) : Matrix (Fin 2) (Fin 2) K := !![1, t; 0, 1]

def lowerShear (t : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; t, 1]

/-- The sampling map B in the five-parameter substitution. -/
def fiveShears (z : Fin 5 → K) : Matrix (Fin 2) (Fin 2) K :=
  upperShear (z 0) * lowerShear (z 1) * upperShear (z 2) *
    lowerShear (z 3) * upperShear (z 4)

theorem fiveShears_det (z : Fin 5 → K) : (fiveShears z).det = 1 := by
  simp only [fiveShears, Matrix.det_mul]
  simp [upperShear, lowerShear, Matrix.det_fin_two]

private theorem threeShears (A : Matrix (Fin 2) (Fin 2) K)
    (h : A.det = 1) (hc : A 1 0 ≠ 0) :
    ∃ x y z : K, upperShear x * lowerShear y * upperShear z = A := by
  rw [Matrix.det_fin_two] at h
  refine ⟨(A 0 0 - 1) / A 1 0, A 1 0, (A 1 1 - 1) / A 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two,
      div_mul_cancel₀ _ hc, mul_div_cancel₀ _ hc]
  all_goals
    field_simp
    <;> first | ring1 | linear_combination h | linear_combination -h

/-- The pivot correction needs only one extra lower shear, even over finite fields. -/
theorem fiveShears_surj (A : Matrix (Fin 2) (Fin 2) K) (h : A.det = 1) :
    ∃ z : Fin 5 → K, fiveShears z = A := by
  have hu : upperShear (0 : K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperShear, Matrix.one_apply]
  obtain ⟨t, ht⟩ : ∃ t : K, (A * lowerShear t) 1 0 ≠ 0 := by
    by_cases hc : A 1 0 = 0
    · have hd : A 1 1 ≠ 0 := by
        intro he
        simp [Matrix.det_fin_two, hc, he] at h
      exact ⟨1, by simp [Matrix.mul_apply, Fin.sum_univ_two, lowerShear, hc, hd]⟩
    · exact ⟨0, by simp [Matrix.mul_apply, Fin.sum_univ_two, lowerShear, hc]⟩
  have hinv : lowerShear t * lowerShear (-t) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hd : (A * lowerShear t).det = 1 := by
    rw [Matrix.det_mul, h]
    simp [lowerShear, Matrix.det_fin_two]
  obtain ⟨x, y, z, he⟩ := threeShears _ hd ht
  refine ⟨![x, y, z, -t, 0], ?_⟩
  change upperShear x * lowerShear y * upperShear z * lowerShear (-t) *
    upperShear 0 = A
  rw [he, hu, mul_one, mul_assoc, hinv, mul_one]

end Q484.Crystal
