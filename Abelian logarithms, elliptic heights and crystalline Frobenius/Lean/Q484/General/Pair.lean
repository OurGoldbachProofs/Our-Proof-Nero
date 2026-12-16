import Mathlib

namespace Q484.General
variable {κ : Type}

theorem tensor_pair (k : ℕ) (v w : κ → ℂ) (hi : LinearIndependent ℂ ![v,w]) :
    LinearIndependent ℂ ![(fun x : Fin (k+1) → κ => ∏ i, v (x i)),
      (fun x : Fin (k+1) → κ => ∏ i, w (x i))] := by
  have hv : v ≠ 0 := hi.ne_zero 0
  have hw : w ≠ 0 := hi.ne_zero 1
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj'⟩ := Function.ne_iff.mp hw
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro a ha
  rw [Fin.sum_univ_two] at ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have slice (t : κ) : ∀ l : Fin 2, (![a 0 * v t ^ k, a 1 * w t ^ k] : Fin 2 → ℂ) l = 0 := by
    apply hi
    rw [Fin.sum_univ_two]
    funext s
    have h := congrFun ha (Fin.cons s (fun _ : Fin k => t))
    simp [Fin.prod_univ_succ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    linear_combination h
  intro l
  fin_cases l
  · exact (mul_eq_zero.mp (show a 0 * v i ^ k = 0 from slice i 0)).resolve_right
      (pow_ne_zero _ hi')
  · exact (mul_eq_zero.mp (show a 1 * w j ^ k = 0 from slice j 1)).resolve_right
      (pow_ne_zero _ hj')

end Q484.General
