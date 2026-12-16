import Q473Plus.Effect.ArrayExceptional
namespace Q473Plus.Effect
open Polynomial
variable {K : Type} [Field K] [CharZero K]
theorem integral_equation {x : K} (h : IsIntegral ℤ x) :
    ∃ n : ℕ, ∃ c : ℕ → ℤ, x^(n+1) =
      ∑ i ∈ Finset.range (n+1), (c i : K) * x^i := by
  let p := minpoly ℤ x
  have hp : p.Monic := minpoly.monic h
  have he : aeval x p = 0 := minpoly.aeval ℤ x
  have hd : 0 < p.natDegree := minpoly.natDegree_pos h
  rw [p.as_sum_range_C_mul_X_pow,Finset.sum_range_succ,hp.coeff_natDegree] at he
  simp only [map_add,map_sum,map_mul,map_intCast,map_pow,aeval_X,map_one,one_mul,
    eq_intCast] at he
  refine ⟨p.natDegree-1,fun i => -p.coeff i,?_⟩
  rw [Nat.sub_add_cancel hd]
  simp only [Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)

omit [CharZero K] in
theorem integral_array [Algebra.IsAlgebraic ℤ K] {I N : Type} [Fintype I]
    (p : I → MvPolynomial N K) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ i, ∀ s ∈ (p i).support, IsIntegral ℤ ((z : K) * (p i).coeff s) := by
  classical
  obtain ⟨z,hz,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (Finset.univ.biUnion fun i => (p i).support.image (p i).coeff)
  refine ⟨z,hz,fun i s hs => ?_⟩
  rw [← zsmul_eq_mul]
  exact h _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hs⟩)
end Q473Plus.Effect
