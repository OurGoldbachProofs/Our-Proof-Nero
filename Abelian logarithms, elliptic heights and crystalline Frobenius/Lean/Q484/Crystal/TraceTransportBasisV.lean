import Q484.Crystal.PDInfinity
import Q484.Crystal.TraceTransportBasisCubic

namespace Q484.Crystal
noncomputable section
open Polynomial

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

def traceInfinityCubic : R[X][X] :=
  C (1 : R[X]) * X^3 + C (C W.a₂ * X) * X^2 +
  C (C W.a₄ * X^2 - C W.a₁ * X) * X + C (C W.a₆ * X^3 - X - C W.a₃ * X^2)

theorem trace_infinity_cubic_eval {A : Type*} [CommRing A] [Algebra R A] (t z : A) :
    (traceInfinityCubic W).eval₂ (aeval z : R[X] →ₐ[R] A).toRingHom t =
      -pdInfinityEq W t z := by
  simp only [traceInfinityCubic, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  change aeval z (1 : R[X]) * t^3 + aeval z (C W.a₂ * X) * t^2 +
    aeval z (C W.a₄ * X^2 - C W.a₁ * X) * t +
    aeval z (C W.a₆ * X^3 - X - C W.a₃ * X^2) = _
  simp only [map_one, map_sub, map_mul, map_pow, aeval_C, aeval_X, pdInfinityEq]
  ring

theorem trace_transport_basis_v :
    ∃ e : pdInfinityRing W ≃ₗ[R] (Fin 3 → R[X]), ∀ f, e.symm f =
      ∑ i : Fin 3, (AdjoinRoot.of (pdInfinityPolynomial W) X)^(i:ℕ) *
        aeval (AdjoinRoot.root (pdInfinityPolynomial W)) (f i) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    haveI := Module.subsingleton R (pdInfinityRing W)
    haveI := Module.subsingleton R (Fin 3 → R[X])
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ => Subsingleton.elim _ _⟩
  | inr h =>
    apply trace_transport_basis_swap (pdInfinityPolynomial W) (traceInfinityCubic W)
    · exact leadingCoeff_cubic (one_ne_zero : (1 : R[X]) ≠ 0)
    · exact natDegree_cubic (one_ne_zero : (1 : R[X]) ≠ 0)
    · have he := trace_transport_bivar_root (traceInfinityCubic W)
      rw [trace_infinity_cubic_eval, neg_eq_zero] at he
      rw [pdInfinity_eval]
      exact he
    · have he := trace_transport_bivar_root (pdInfinityPolynomial W)
      rw [pdInfinity_eval] at he
      rw [trace_infinity_cubic_eval, he, neg_zero]

end
end Q484.Crystal
