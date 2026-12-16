import Q473Plus.Effect.LocalPairing
namespace Q473Plus.Effect
open Polynomial Filter
variable {k S : Type} [Field k] [Field S] [Algebra k S]

theorem monic_relation (A : Subalgebra k S) {x : S} (h : IsIntegral A x) :
    ∃ n : ℕ, ∃ c : Fin n → A, x^n = ∑ i : Fin n, (c i : S) * x^(i : ℕ) := by
  let p := minpoly A x
  have hp : p.Monic := minpoly.monic h
  have he : aeval x p = 0 := minpoly.aeval A x
  rw [p.as_sum_range_C_mul_X_pow,Finset.sum_range_succ,hp.coeff_natDegree] at he
  simp only [map_add,map_sum,map_mul,aeval_C,map_pow,aeval_X,map_one,one_mul] at he
  refine ⟨p.natDegree,fun i => -p.coeff i,?_⟩
  rw [← Fin.sum_univ_eq_sum_range] at he
  simp only [Subalgebra.coe_neg,neg_mul,Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)

theorem integral_twist (A : Subalgebra k S) (x u : S) {n : ℕ} (c : Fin n → S)
    (eq : x^n = ∑ i : Fin n, c i * x^(i : ℕ))
    (hu : u ∈ A) (hc : ∀ i, c i * u ∈ A) : IsIntegral A (x*u) := by
  have mem (i : Fin n) : c i * u^(n-i.val) ∈ A := by
    rw [show n-i.val = 1 + (n-i.val-1) by omega,pow_add,pow_one,← mul_assoc]
    exact A.mul_mem (hc i) (A.pow_mem hu _)
  let d := fun i : Fin n => (⟨_,mem i⟩ : A)
  refine ⟨X^n - ∑ i : Fin n, C (d i) * X^i.val,monic_X_pow_sub (degree_sum_fin_lt d),?_⟩
  change aeval (x*u) (X^n - ∑ i : Fin n, C (d i) * X^i.val) = 0
  rw [map_sub,sub_eq_zero,map_pow,aeval_X,mul_pow,eq,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,aeval_C,map_pow,aeval_X,mul_pow]
  change c i * x^i.val * u^n = c i * u^(n-i.val) * (x^i.val * u^i.val)
  rw [mul_mul_mul_comm (c i) (u^(n-i.val)),← pow_add,Nat.sub_add_cancel i.isLt.le]
end Q473Plus.Effect
