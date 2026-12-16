import Mathlib

namespace Q484.Crystal
variable {G : Type*} [AddCommGroup G]

theorem trace_slope_telescope_nsmul {M : Type*} [AddCommGroup M]
    (d : G → M) (R T : G) (N : ℕ) (s : ℕ → M) (hT : N • T = 0)
    (h : ∀ i < N, d (R + (i+1) • T) = d (R + i • T) + d T - s i) :
    N • d T = ∑ i ∈ Finset.range N, s i := by
  apply sub_eq_zero.mp
  calc
    N • d T - ∑ i ∈ Finset.range N, s i =
        ∑ i ∈ Finset.range N, (d T - s i) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range]
    _ = ∑ i ∈ Finset.range N, (d (R + (i+1) • T) - d (R + i • T)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [h i (Finset.mem_range.mp hi),sub_right_comm,add_sub_cancel_left]
    _ = d (R + N • T) - d (R + (0 : ℕ) • T) :=
      Finset.sum_range_sub (fun i : ℕ => d (R + i • T)) N
    _ = 0 := by rw [hT,zero_smul,sub_self]

theorem trace_slope_telescope {K : Type*} [Field K]
    (d : G → K) (R T : G) (N : ℕ) (s : ℕ → K) (hT : N • T = 0)
    (h : ∀ i < N, d (R + (i+1) • T) = d (R + i • T) + d T - s i) :
    (N : K) * d T = ∑ i ∈ Finset.range N, s i := by
  rw [← nsmul_eq_mul]
  exact trace_slope_telescope_nsmul d R T N s hT h

end Q484.Crystal
