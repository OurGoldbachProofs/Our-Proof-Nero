import Q484.Height.BernardiFWDiag
import Q484.Height.BernardiTaylor

namespace Q484.Height
open PowerSeries

theorem diag_bernardiTaylor (σ : PowerSeries ℂ) (u s : ℂ) :
    diag (bernardiTaylor σ u) s = rescale (s+u) σ := by
  ext n
  rw [coeff_diag, coeff_rescale, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => s ^ i * coeff j (coeff i (bernardiTaylor σ u))), add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [bernardiTaylor_coeff, Nat.sub_add_cancel h]
  ring

theorem diag_C (A : PowerSeries ℂ) (s : ℂ) : diag (C A) s = A := by
  ext n
  rw [coeff_diag, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => s ^ i * coeff j (coeff i (C A))), Finset.sum_eq_single 0]
  · simp [coeff_C]
  · intro i _ hi
    simp [coeff_C, hi, Ne.symm hi]
  · simp

end Q484.Height
