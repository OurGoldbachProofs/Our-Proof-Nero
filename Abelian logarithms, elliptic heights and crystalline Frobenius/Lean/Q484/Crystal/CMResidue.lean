import Q484.Crystal.CMWeierstrass
import Q484.Crystal.PointFrob

namespace Q484.Crystal
open MvPolynomial
open scoped Classical

theorem cm_reduction_residue {K R Γ O k k₀ : Type*}
    [Field K] [Algebra ℚ K] [Ring R] [Algebra ℚ R]
    [LinearOrderedCommGroupWithZero Γ] [Ring O]
    [Field k₀] [Fintype k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k] [Infinite k]
    (p a : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k₀ = p ^ a)
    [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (E : WeierstrassCurve.Affine k₀) [(E.baseChange k).toAffine.IsElliptic]
    (i : K →ₐ[ℚ] R) (v w : Valuation K Γ)
    (same : ∀ q : ℚ, v (algebraMap ℚ K q) = w (algebraMap ℚ K q))
    (π : K) (sep : v π ≠ w π)
    (r : O →+* R) (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, r x = (n : R) * y)
    (integral : ∀ x : O, ∃ b d : ℤ, x ^ 2 = (b : O) * x + (d : O))
    (F : O) (hF : r F = i π) (act : O →+* AddMonoid.End (E.baseChange k).toAffine.Point)
    (action : act F = pointFrob p a E (residuePower_fixed_of_card (K := k) p a card))
    (formula : ∀ u : O, u ≠ 0 → ∃ P Q : Bool → MvPolynomial Bool k,
      (∀ l, ∃ z ∈ affineOpen (E.baseChange k).toAffine, eval (affineCoords (E.baseChange k).toAffine z) (Q l) ≠ 0) ∧
      ∀ x ∈ affineOpen (E.baseChange k).toAffine, (∀ l, eval (affineCoords (E.baseChange k).toAffine x) (Q l) ≠ 0) →
        act u x ∈ affineOpen (E.baseChange k).toAffine ∧ ∀ l, affineCoords (E.baseChange k).toAffine (act u x) l =
          eval (affineCoords (E.baseChange k).toAffine x) (P l) / eval (affineCoords (E.baseChange k).toAffine x) (Q l)) :
    Function.Surjective i := by
  refine cm_reduction_weierstrass p a (E.baseChange k).toAffine i v w same π sep r clear
    integral F hF act ?_ ?_ formula
  · rw [action]
    exact pointFrob_stable p a E _
  · rw [action]
    exact pointFrob_coords p a E _

end Q484.Crystal
