import Q484.Crystal.FiniteModel
import Q484.Crystal.CMSpread
import Q484.Crystal.CMOpen

namespace Q484.Crystal

open Polynomial Module

/-- A single relative endomorphism defined over a finite type parameter
algebra. Generic restriction is faithful, closed restriction need not be.
The chart and the relative algebra can be chosen after fixing x. -/
theorem scalar_of_finite_model {ι k L B σ R A : Type*}
    [Infinite ι] [Field k] [IsAlgClosed k] [Field L]
    [Algebra k[X] L] [Algebra (RatFunc k) L] [IsScalarTower k[X] (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] [CommRing B] [Algebra k[X] B]
    [Fintype σ] [DivisionRing R] [Algebra ℚ R] [Ring A] [Algebra ℚ A]
    (K : ι → Type*) [∀ t, Field (K t)] [∀ t, Algebra ℚ (K t)]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Nontrivial (S t)] [∀ t, Algebra ℚ (S t)]
    (i : ∀ t, K t →ₐ[ℚ] S t) (hi : ∀ t, Function.Surjective (i t))
    (hk : ∀ t, finrank ℚ (K t) = 2)
    (hne : ∀ t u, t ≠ u → ¬ Nonempty (K t ≃ₐ[ℚ] K u))
    (j : ι → k) (iso : ∀ t u, j t = j u → Nonempty (S t ≃ₐ[ℚ] S u))
    (g : B →ₐ[k[X]] L) (c : σ → B)
    (hc : Function.Surjective (MvPolynomial.eval₂Hom (algebraMap k[X] B) c))
    (generic : A →ₐ[ℚ] R) (faithful : Function.Injective generic)
    (fibre : ∀ t, ∀ y : B →+* k, (∀ p : k[X], y (algebraMap k[X] B p) = p.eval (j t)) →
      Nonempty (A →ₐ[ℚ] S t))
    (x : R) (a : A) (ha : generic a = x)
    (p : Polynomial ℚ) (hp : p.natDegree = 2) (he : aeval x p = 0) :
    ∃ q : ℚ, x = algebraMap ℚ R q := by
  obtain ⟨f,hf,hs⟩ := finite_model_points k g c hc
  have hj := distinct_cm_j j K S i hi hne iso
  apply scalar_of_cm_spread K S i hi hk hne x p hp he
  refine spread_outside_finite j hj _ f hf ?_
  intro t ht
  obtain ⟨y,hy⟩ := hs (j t) ht
  obtain ⟨φ⟩ := fibre t y hy
  have hz : aeval a (minpoly ℚ x) = 0 := by
    apply faithful
    rw [← aeval_algHom_apply,ha,minpoly.aeval,map_zero]
  exact ⟨φ a, by rw [aeval_algHom_apply,hz,map_zero]⟩

end Q484.Crystal
