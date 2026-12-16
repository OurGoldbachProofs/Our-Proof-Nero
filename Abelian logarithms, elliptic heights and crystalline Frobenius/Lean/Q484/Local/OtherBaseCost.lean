import Q484.AddChange.IntegerCost
import Q484.Local.CoefficientHeight

namespace Q484.Local
open NumberField Module Q484.AddChange

variable {F : Type*} [Field F] [NumberField F] (M N : ℕ) (d : ℝ)

noncomputable def otherBase (v : FinitePlace F) : ℝ :=
  Real.log ((v (M : F))⁻¹) + d * (Real.log ((v (M : F))⁻¹) + Real.log ((v (N : F))⁻¹))

theorem otherBase_nonneg (hd : 0 ≤ d) (v : FinitePlace F) :
    0 ≤ otherBase M N d v :=
  add_nonneg (integerLog_nonneg M v)
    (mul_nonneg hd (add_nonneg (integerLog_nonneg M v) (integerLog_nonneg N v)))

theorem otherBaseCost (hM : 0 < M) (hN : 0 < N) (hd : 0 ≤ d)
    (q : Finset (FinitePlace F)) :
    coefficientCost q (otherBase M N d) (fun _ => 0) ≤
      Real.log M + d * (Real.log M + Real.log N) := by
  simp only [coefficientCost, otherBase, mul_zero, Finset.sum_const_zero, add_zero,
    add_div, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (integerCost_le M hM q) (mul_le_mul_of_nonneg_left
    (add_le_add (integerCost_le M hM q) (integerCost_le N hN q)) hd)

end Q484.Local
