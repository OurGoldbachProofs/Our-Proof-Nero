import Q484.Crystal.CMAffineReduction
import Q484.Crystal.PointFaithful
import Q484.Crystal.AffineChart
import Q484.Crystal.InfPoints

namespace Q484.Crystal
open MvPolynomial

/-- Single split CM fibre, using the actual Weierstrass point group.
The action is specified on the complement of the zeros of two denominators.
Each denominator only needs one point witnessing nonvanishing. -/
theorem cm_reduction_weierstrass {K R Γ O k : Type*}
    [Field K] [Algebra ℚ K] [Ring R] [Algebra ℚ R]
    [LinearOrderedCommGroupWithZero Γ] [Ring O]
    [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k] (p a : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (i : K →ₐ[ℚ] R) (v w : Valuation K Γ)
    (same : ∀ q : ℚ, v (algebraMap ℚ K q) = w (algebraMap ℚ K q))
    (π : K) (sep : v π ≠ w π)
    (r : O →+* R) (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, r x = (n : R) * y)
    (integral : ∀ x : O, ∃ b d : ℤ, x ^ 2 = (b : O) * x + (d : O))
    (F : O) (hF : r F = i π) (act : O →+* AddMonoid.End E.Point)
    (stable : ∀ x ∈ affineOpen E, act F x ∈ affineOpen E)
    (frob : ∀ x ∈ affineOpen E, ∀ l, affineCoords E (act F x) l = affineCoords E x l ^ (p ^ a))
    (formula : ∀ u : O, u ≠ 0 → ∃ P Q : Bool → MvPolynomial Bool k,
      (∀ l, ∃ z ∈ affineOpen E, eval (affineCoords E z) (Q l) ≠ 0) ∧
      ∀ x ∈ affineOpen E, (∀ l, eval (affineCoords E x) (Q l) ≠ 0) →
        act u x ∈ affineOpen E ∧ ∀ l, affineCoords E (act u x) l =
          eval (affineCoords E x) (P l) / eval (affineCoords E x) (Q l)) :
    Function.Surjective i := by
  let : Infinite E.Point := infinite_affine_points E
  refine cm_reduction_of_affine_formulas p a i v w same π sep r clear integral F hF act ?_
    (affineOpen E) (affineCoords E) (affineCoords_inj E) stable frob (affineLinear E)
    (affineCubic E) (affineLinear_degree E) (affineCubic_degree E)
    (affineOpen_finite E) (affineCoords_curve E) formula
  refine affine_action_faithful act (affineOpen E) (affineOpen_finite E) (fun h => h rfl)
    (affineCoords E) (affineCoords_inj E) (affineLinear E) (affineCubic E)
    (affineLinear_degree E) (affineCubic_degree E) (affineCoords_curve E) ?_
  intro u hu
  obtain ⟨_,Q,hn,he⟩ := formula u hu
  exact ⟨Q,hn,fun x hx hq => (he x hx hq).1⟩

end Q484.Crystal

