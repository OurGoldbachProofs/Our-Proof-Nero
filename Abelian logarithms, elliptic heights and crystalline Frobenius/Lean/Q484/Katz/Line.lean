import Q484.Crystal.Katz
import Q484.Crystal.KatzOrbit

namespace Q484.Katz
open Q484.Crystal

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {M : Matrix (Fin 2) (Fin 2) K} {a x : K} {v : Fin 2 → K}

theorem katz_eigen_of_root (gen : KatzOrbit F M)
    (root : a ^ 2 - M.trace * a + M.det = 0) :
    KatzEigen M a ((a - M 1 1) / M 1 0) := by
  have hc := katz_lower gen
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two] at root
  constructor
  · apply mul_right_cancel₀ hc
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc, mul_assoc, div_mul_cancel₀ _ hc]
    linear_combination -root
  · rw [mul_comm (M 1 0), div_mul_cancel₀ _ hc, sub_add_cancel]

theorem katz_eigen_unique (gen : KatzOrbit F M) (h : KatzEigen M a x) :
    x = (a - M 1 1) / M 1 0 := by
  rw [eq_div_iff (katz_lower gen), mul_comm, eq_sub_iff_add_eq]
  exact h.2

theorem katz_normalize (gen : KatzOrbit F M) (hv : v ≠ 0)
    (he : M.mulVec v = a • v) :
    v 1 ≠ 0 ∧ KatzEigen M a (v 0 / v 1) ∧
      v 0 / v 1 = (a - M 1 1) / M 1 0 := by
  have row (i : Fin 2) : M i 0 * v 0 + M i 1 * v 1 = a * v i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun he i
  have h1 : v 1 ≠ 0 := by
    intro hz
    have h0 : v 0 = 0 := by
      apply (mul_eq_zero.mp (show M 1 0 * v 0 = 0 by
        simpa [hz] using row 1)).resolve_left (katz_lower gen)
    apply hv
    funext i
    fin_cases i
    · exact h0
    · exact hz
  have h : KatzEigen M a (v 0 / v 1) := by
    constructor
    · apply mul_right_cancel₀ h1
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h1, mul_assoc, div_mul_cancel₀ _ h1]
      exact row 0
    · apply mul_right_cancel₀ h1
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h1]
      exact row 1
  exact ⟨h1, h, katz_eigen_unique gen h⟩

end Q484.Katz
