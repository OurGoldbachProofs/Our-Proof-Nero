import Mathlib

namespace Q484.Mixed

variable {K ι : Type*} [Field K]

/-- Finite linear independence of distinct geometric progressions.
Subtracting a multiple of the original relation from its shift removes one term. -/
theorem geometric_coefficients_zero (a : ι → K) (ha : Function.Injective a)
    (s : Finset ι) (c : ι → K)
    (h : ∀ n : ℕ, ∑ i ∈ s, c i * a i ^ n = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    have shifted : ∀ n : ℕ, ∑ i ∈ s, c i * (a i - a j) * a i ^ n = 0 := by
      intro n
      calc
        _ = ∑ i ∈ insert j s, c i * (a i - a j) * a i ^ n := by
          rw [Finset.sum_insert hj]
          simp
        _ = (∑ i ∈ insert j s, c i * a i ^ (n + 1)) -
            (∑ i ∈ insert j s, c i * a i ^ n) * a j := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := by rw [h, h, zero_mul, sub_zero]
    have rest : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hij : i ≠ j := by
        intro e
        exact hj (e ▸ hi)
      exact (mul_eq_zero.mp (ih (fun k => c k * (a k - a j)) shifted i hi)).resolve_right
        (sub_ne_zero.mpr (ha.ne hij))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have hz := h 0
      have hs : ∑ k ∈ s, c k * a k ^ 0 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [rest k hk, zero_mul]
      rw [Finset.sum_insert hj, hs] at hz
      simpa using hz
    · exact rest i hi

variable [Fintype ι]

/-- An integral character taking value one detects any collision between
two evaluations of ordinary monomials. -/
theorem torus_monomial_injective (x : ι → K) (hx : ∀ i, x i ≠ 0)
    (hind : ∀ z : ι → ℤ, (∏ i, x i ^ z i) = 1 → z = 0) :
    Function.Injective (fun d : ι →₀ ℕ => ∏ i, x i ^ d i) := by
  intro d e he
  change (∏ i, x i ^ d i) = ∏ i, x i ^ e i at he
  have hz : (fun i => (d i : ℤ) - (e i : ℤ)) = 0 := by
    apply hind
    calc
      _ = ∏ i, x i ^ d i / x i ^ e i := by
        refine Finset.prod_congr rfl ?_
        intro i _
        rw [zpow_sub₀ (hx i), zpow_natCast, zpow_natCast]
      _ = 1 := by
        rw [Finset.prod_div_distrib, he, div_self (Finset.prod_ne_zero_iff.mpr
          (fun i _ => pow_ne_zero _ (hx i)))]
  ext i
  have hi : (d i : ℤ) - (e i : ℤ) = 0 := congrFun hz i
  exact_mod_cast sub_eq_zero.mp hi

/-- Section 5.1, line 1347. The vanishing ideal of the nonnegative powers
of a multiplicatively independent tuple in the affine ambient space is zero.
In particular these powers are Zariski dense in the open torus. -/
theorem torus_cyclic_dense (x : ι → K) (hx : ∀ i, x i ≠ 0)
    (hind : ∀ z : ι → ℤ, (∏ i, x i ^ z i) = 1 → z = 0)
    (f : MvPolynomial ι K)
    (hf : ∀ n : ℕ, MvPolynomial.eval (fun i => x i ^ n) f = 0) :
    f = 0 := by
  classical
  have h : ∀ n : ℕ, ∑ d ∈ f.support, f.coeff d * (∏ i, x i ^ d i) ^ n = 0 := by
    intro n
    refine Eq.trans ?_ (hf n)
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have zero := geometric_coefficients_zero _ (torus_monomial_injective x hx hind)
    f.support (fun d => f.coeff d) h
  ext d
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hd
  exact hd (zero d (MvPolynomial.mem_support_iff.mpr hd))

end Q484.Mixed
