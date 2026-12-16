import Q484.Crystal.CMPointReduction
import Q484.Crystal.PlaneFinite
import Q484.Crystal.PlaneNormalForm

namespace Q484.Crystal

open MvPolynomial

/-- At a split CM place, the geometric endomorphism algebra equals the
CM field. The point action is only needed for the integral order.
The zero endomorphism need not be represented in the affine chart. -/
theorem cm_reduction_of_affine_formulas {K R Γ O G k : Type*}
    [Field K] [Algebra ℚ K] [Ring R] [Algebra ℚ R]
    [LinearOrderedCommGroupWithZero Γ] [Ring O] [AddCommGroup G] [Infinite G]
    [Field k] (p a : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (i : K →ₐ[ℚ] R) (v w : Valuation K Γ)
    (same : ∀ q : ℚ, v (algebraMap ℚ K q) = w (algebraMap ℚ K q))
    (π : K) (sep : v π ≠ w π)
    (r : O →+* R) (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, r x = (n : R) * y)
    (integral : ∀ x : O, ∃ b d : ℤ, x ^ 2 = (b : O) * x + (d : O))
    (F : O) (hF : r F = i π) (act : O →+* AddMonoid.End G)
    (faithful : Function.Injective act)
    (U : Set G) (c : G → Bool → k) (hc : Set.InjOn c U)
    (stable : ∀ x ∈ U, act F x ∈ U)
    (frob : ∀ x ∈ U, ∀ l, c (act F x) l = c x l ^ (p ^ a))
    (h f : Polynomial k) (hh : h.natDegree ≤ 1) (hf : f.natDegree = 3)
    (hU : Uᶜ.Finite)
    (curve : ∀ z ∈ U, c z true ^ 2 + h.eval (c z false) * c z true = f.eval (c z false))
    (formula : ∀ u : O, u ≠ 0 → ∃ P Q : Bool → MvPolynomial Bool k,
      (∀ l, ∃ z ∈ U, eval (c z) (Q l) ≠ 0) ∧
      ∀ x ∈ U, (∀ l, eval (c x) (Q l) ≠ 0) →
        act u x ∈ U ∧ ∀ l, c (act u x) l = eval (c x) (P l) / eval (c x) (Q l)) :
    Function.Surjective i := by
  apply cm_reduction_of_point_formulas p a i v w same π sep r clear integral F hF act
    faithful U c hc stable frob
  intro u hu
  obtain ⟨P,Q,nonzero,form⟩ := formula u hu
  refine ⟨P,Q,plane_cofinite_denominators U hU c hc h f hh hf curve Q ?_,form⟩
  intro l
  obtain ⟨A,B,he⟩ := plane_normal_form h f (Q l)
  refine ⟨A,B,?_,fun z hz => he (c z) (curve z hz)⟩
  obtain ⟨z,hz,hn⟩ := nonzero l
  by_contra! e
  apply hn
  rw [he (c z) (curve z hz),e.1,e.2]
  simp

end Q484.Crystal
