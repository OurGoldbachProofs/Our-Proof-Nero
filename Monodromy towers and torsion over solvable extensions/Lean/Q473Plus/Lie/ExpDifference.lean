import Q473Plus.Lie.FactorialDifference
namespace Q473Plus.Lie
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A] [ContinuousSMul ℤ_[p] A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_difference (ι : A →+* T) (cont : Continuous ι)
    (n : ℕ) (x y : A) (hx : ∃ a : A, x = (p : ℤ_[p]) • a)
    (hy : ∃ b : A, y = (p : ℤ_[p]) • b) (h : ∃ z : A, x-y = (p : ℤ_[p])^n • z)
    (sx : ι x ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (sy : ι y ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius) :
    ∃ z : A, exp (ι x) - exp (ι y) = ι ((p : ℤ_[p])^n • z) := by
  let F : A →+ T :=
    { toFun := fun a => ι ((p : ℤ_[p])^n • a)
      map_zero' := by simp
      map_add' := by intros; rw [smul_add,map_add] }
  have cf : Continuous F := cont.comp (continuous_const.smul continuous_id)
  have cl : IsClosed (F.range : Set T) := (isCompact_range cf).isClosed
  have eq : exp (ι x) - exp (ι y) ∈ F.range := by
    apply Q473Plus.Exact.closedSeriesError F.range cl
      (expSeries_hasSum_exp_of_mem_ball' (ι x) sx)
      (expSeries_hasSum_exp_of_mem_ball' (ι y) sy)
    intro i
    obtain ⟨z,hz⟩ := factorial_difference n x y hx hy h i
    refine ⟨z,?_⟩
    change ι ((p : ℤ_[p])^n • z) = (i.factorial : ℚ_[p])⁻¹ • (ι x)^i -
      (i.factorial : ℚ_[p])⁻¹ • (ι y)^i
    rw [← smul_sub,← map_pow,← map_pow,← map_sub,hz,Nat.cast_smul_eq_nsmul,
      map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],inv_smul_smul₀]
    exact_mod_cast Nat.factorial_ne_zero i
  obtain ⟨z,hz⟩ := eq
  exact ⟨z,hz.symm⟩
end Q473Plus.Lie
