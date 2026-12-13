import GapsWeights
namespace Gaps
theorem Sieve.Estimates.all_six (h : Sieve.Estimates) : Ffix 3 = 6 ∧ F 3 = 6 := by
  have a := Ffix_linear_of_sieve h.fixed (by decide : 3 ≤ 3)
  have b := Ffix_le_F 3
  have c := F_le_factorial 3
  rw [show Nat.factorial 3 = 6 by decide] at c
  omega

theorem figure_separation :
    Separated (7/5) ![14,4,6] ∧ ¬ Separated (3/2) ![14,4,6] := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val, Fin.forall_fin_succ]
  · intro h
    have bad := h 1 2 (by decide)
    norm_num at bad
#print axioms Sieve.Estimates.all_six
#print axioms figure_separation
end Gaps
