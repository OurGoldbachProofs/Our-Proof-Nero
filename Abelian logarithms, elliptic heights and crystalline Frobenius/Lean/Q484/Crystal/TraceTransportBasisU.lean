import Q484.Crystal.TraceTransportBasisCubic

namespace Q484.Crystal
open Polynomial WeierstrassCurve
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

def traceTransportCubicU : R[X][X] :=
  C 1 * X^3 + C (C W.a₂)*X^2 + C (C W.a₄ - C W.a₁ * X)*X +
    C (C W.a₆ - X^2 - C W.a₃ * X)

theorem trace_transport_basis_u_eval {A : Type*} [CommRing A] [Algebra R A] (x y : A) :
    W.polynomial.eval₂ (aeval x : R[X] →ₐ[R] A).toRingHom y =
      - (traceTransportCubicU W).eval₂ (aeval y : R[X] →ₐ[R] A).toRingHom x := by
  simp only [Affine.polynomial, traceTransportCubicU, eval₂_sub, eval₂_add, eval₂_mul,
    eval₂_pow, eval₂_X, eval₂_C]
  change y^2 + aeval x (C W.a₁ * X + C W.a₃) * y -
    aeval x (X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆) =
    -(aeval y (1 : R[X]) * x^3 + aeval y (C W.a₂) * x^2 +
    aeval y (C W.a₄ - C W.a₁ * X) * x + aeval y (C W.a₆ - X^2 - C W.a₃ * X))
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
  ring

set_option maxHeartbeats 800000 in
theorem trace_transport_basis_u :
    ∃ e : W.CoordinateRing ≃ₗ[R] (Fin 3 → R[X]), ∀ f, e.symm f =
      ∑ i : Fin 3, (AdjoinRoot.of W.polynomial X)^(i:ℕ) *
        aeval (AdjoinRoot.root W.polynomial) (f i) := by
  rcases subsingleton_or_nontrivial R with h | h
  · letI := Module.subsingleton R (Fin 3 → R[X])
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ => Subsingleton.elim _ _⟩
  have hm : (traceTransportCubicU W).Monic := by
    unfold traceTransportCubicU Monic
    exact leadingCoeff_cubic one_ne_zero
  have hd : (traceTransportCubicU W).natDegree = 3 := by
    unfold traceTransportCubicU
    exact natDegree_cubic one_ne_zero
  apply trace_transport_basis_swap W.polynomial _ hm hd
  · rw [trace_transport_basis_u_eval, trace_transport_bivar_root, neg_zero]
  · have he := trace_transport_basis_u_eval W (AdjoinRoot.of W.polynomial X)
      (AdjoinRoot.root W.polynomial)
    rw [trace_transport_bivar_root] at he
    exact neg_eq_zero.mp he.symm

theorem trace_transport_basis_u_mul (e : W.CoordinateRing ≃ₗ[R] (Fin 3 → R[X]))
    (he : ∀ f, e.symm f = ∑ i : Fin 3, (AdjoinRoot.of W.polynomial X)^(i:ℕ) *
      aeval (AdjoinRoot.root W.polynomial) (f i)) (f : Fin 3 → R[X]) :
    e.symm (fun i => X * f i) = AdjoinRoot.root W.polynomial * e.symm f := by
  rw [he, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_X, mul_left_comm]

end
end Q484.Crystal
