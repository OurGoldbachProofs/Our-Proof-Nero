import Q484.Crystal.CMReduction
import Q484.Crystal.CMOrders
import Q484.Crystal.CMOrderCommute
import Q484.Crystal.FrobResidue

namespace Q484.Crystal

open MvPolynomial

/-- At a split CM place, the geometric endomorphism algebra equals the
CM field. The point action is only needed for the integral order.
The zero endomorphism need not be represented in the affine chart. -/
theorem cm_reduction_of_point_formulas {K R Γ O G k ι : Type*}
    [Field K] [Algebra ℚ K] [Ring R] [Algebra ℚ R]
    [LinearOrderedCommGroupWithZero Γ] [Ring O] [AddCommGroup G] [Infinite G]
    [Field k] [Fintype ι] (p a : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (i : K →ₐ[ℚ] R) (v w : Valuation K Γ)
    (same : ∀ q : ℚ, v (algebraMap ℚ K q) = w (algebraMap ℚ K q))
    (π : K) (sep : v π ≠ w π)
    (r : O →+* R) (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, r x = (n : R) * y)
    (integral : ∀ x : O, ∃ b d : ℤ, x ^ 2 = (b : O) * x + (d : O))
    (F : O) (hF : r F = i π) (act : O →+* AddMonoid.End G)
    (faithful : Function.Injective act)
    (U : Set G) (c : G → ι → k) (hc : Set.InjOn c U)
    (stable : ∀ x ∈ U, act F x ∈ U)
    (frob : ∀ x ∈ U, ∀ l, c (act F x) l = c x l ^ (p ^ a))
    (formula : ∀ u : O, u ≠ 0 → ∃ P Q : ι → MvPolynomial ι k,
      {x | ¬ (x ∈ U ∧ ∀ l, eval (c x) (Q l) ≠ 0)}.Finite ∧
      ∀ x ∈ U, (∀ l, eval (c x) (Q l) ≠ 0) →
        act u x ∈ U ∧ ∀ l, c (act u x) l = eval (c x) (P l) / eval (c x) (Q l)) :
    Function.Surjective i := by
  apply cm_reduction_surjective i v w same π sep _ (cm_order_quadratic r clear integral)
  refine cm_order_commute_image r clear F ?_ (i π) hF
  intro u
  by_cases hu : u = 0
  · subst u
    exact ⟨1, Nat.one_pos, Commute.zero_right _⟩
  obtain ⟨P,Q,good,h⟩ := formula u hu
  obtain ⟨m,hm,comm⟩ := frob_commute_cofinite_q p a (act F) (act u) U c hc stable frob P Q good h
  refine ⟨m,hm,?_⟩
  change F ^ m * u = u * F ^ m
  apply faithful
  rw [map_mul,map_mul,map_pow]
  exact comm.eq

end Q484.Crystal
