import Q473Plus.ShiftedFactorial
namespace Q473Plus
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A] [IsTopologicalRing A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem integral_exp_factor (ι : A →+* T) (cont : Continuous ι)
    (x : A) (hx : ∃ a : A, x = (p : ℤ_[p])^2 • a)
    (sx : ι x ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius) :
    ∃ z : A, exp (ι x) = ι (1 + x * (1 + p • z)) := by
  let F : A →+ T :=
    { toFun := fun a => ι (x * (p • a))
      map_zero' := by simp
      map_add' := fun a b => by rw [smul_add,mul_add,map_add] }
  have cf : Continuous F := cont.comp (continuous_const.mul (continuous_id.nsmul p))
  have cl : IsClosed (F.range : Set T) := (isCompact_range cf).isClosed
  have s := (hasSum_nat_add_iff' 2).mpr (expSeries_hasSum_exp_of_mem_ball' (ι x) sx)
  have tail : exp (ι x) - (1 + ι x) ∈ F.range := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,
      Nat.factorial_one,Nat.cast_one,inv_one,pow_zero,pow_one,one_smul] at s
    apply cl.mem_of_tendsto s
    apply Filter.Eventually.of_forall
    intro u
    apply F.range.sum_mem
    intro j _
    obtain ⟨z,hz⟩ := shifted_factorial_term x hx j
    refine ⟨z,?_⟩
    change ι (x * (p • z)) = ((j+2).factorial : ℚ_[p])⁻¹ • (ι x)^(j+2)
    rw [← map_pow,hz,Nat.cast_smul_eq_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p] (j+2).factorial (ι (x * (p • z))),inv_smul_smul₀]
    exact_mod_cast Nat.factorial_ne_zero (j+2)
  obtain ⟨z,hz⟩ := tail
  refine ⟨z,?_⟩
  change ι (x * (p • z)) = _ at hz
  rw [mul_add,mul_one,← add_assoc,map_add,hz,map_add,map_one]
  abel
end Q473Plus

