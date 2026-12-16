import Mathlib

namespace Q484.Katz

theorem matrix_ordinary_sep {K : Type*} [NormedField K] [IsUltrametricDist K]
    {M : Matrix (Fin 2) (Fin 2) K} (hd : ‖M.det‖ < 1) (ht : ‖M.trace‖ = 1) :
    M.trace ^ 2 ≠ 4 * M.det := by
  have h2 : ‖(2 : K)‖ ≤ 1 := by
    simpa [one_add_one_eq_two] using IsUltrametricDist.norm_add_le_max (1 : K) 1
  have h4 : ‖(4 : K)‖ ≤ 1 := by
    rw [show (4 : K) = 2 + 2 by norm_num]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 h2)
  intro h
  have he := congrArg norm h
  rw [norm_pow, ht, one_pow, norm_mul] at he
  exact (hd.not_ge (he.le.trans (mul_le_of_le_one_left (norm_nonneg _) h4)))

end Q484.Katz
