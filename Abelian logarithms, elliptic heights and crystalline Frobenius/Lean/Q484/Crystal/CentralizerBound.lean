import Mathlib

namespace Q484.Crystal

/-- The centralizer of a nonscalar two-by-two matrix is spanned by
the identity and that matrix, over any field. -/
theorem centralizer_span_two {K : Type*} [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K)
    (hn : ∀ t : K, A ≠ t • (1 : Matrix (Fin 2) (Fin 2) K))
    (hc : A * B = B * A) :
    ∃ s t : K, B = s • (1 : Matrix (Fin 2) (Fin 2) K) + t • A := by
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hc
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hc
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hc
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂
  suffices ∃ t : K, B 0 1 = t * A 0 1 ∧ B 1 0 = t * A 1 0 ∧
      B 1 1 - B 0 0 = t * (A 1 1 - A 0 0) by
    obtain ⟨t,ht,hu,hv⟩ := this
    refine ⟨B 0 0 - t * A 0 0,t,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ht, hu]
    linear_combination hv
  by_cases h : A 0 1 = 0
  · by_cases k : A 1 0 = 0
    · have l : A 1 1 - A 0 0 ≠ 0 := by
        intro he
        apply hn (A 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, k, sub_eq_zero.mp he]
      refine ⟨(B 1 1 - B 0 0) / (A 1 1 - A 0 0), ?_, ?_, (div_mul_cancel₀ _ l).symm⟩
      · rw [h, mul_zero]
        apply mul_left_cancel₀ l
        rw [h] at h₁
        linear_combination -h₁
      · rw [k, mul_zero]
        apply mul_left_cancel₀ l
        rw [k] at h₂
        linear_combination h₂
    · refine ⟨B 1 0 / A 1 0, ?_, (div_mul_cancel₀ _ k).symm, ?_⟩
      · field_simp
        linear_combination -h₀
      · field_simp
        linear_combination -h₂
  · refine ⟨B 0 1 / A 0 1, (div_mul_cancel₀ _ h).symm, ?_, ?_⟩
    · field_simp
      linear_combination h₀
    · field_simp
      linear_combination h₁

end Q484.Crystal
