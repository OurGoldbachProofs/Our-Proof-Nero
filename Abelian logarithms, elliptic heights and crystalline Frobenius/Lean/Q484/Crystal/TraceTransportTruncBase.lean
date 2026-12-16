import Q484.Crystal.TraceTransportTruncForms

namespace Q484.Crystal
open Polynomial KaehlerDifferential

variable {R A A' B : Type*} [CommRing R] [CommRing A] [CommRing A'] [CommRing B]
  [Algebra R A] [Algebra R A'] [Algebra R B] {N : ℕ}
  (hN : (N : A) = 0) (hN' : (N : A') = 0)
  (f : A →ₐ[R] A')
  (g : AdjoinRoot (X^N : A[X]) →ₐ[R] AdjoinRoot (X^N : A'[X]))
  (hc : ∀ a : A, g (algebraMap A (AdjoinRoot (X^N : A[X])) a) =
    algebraMap A' (AdjoinRoot (X^N : A'[X])) (f a))
  (hx : g (AdjoinRoot.root (X^N : A[X])) = AdjoinRoot.root (X^N : A'[X]))

include hc hx

theorem trace_trunc_base_mk (P : A[X]) :
    g (AdjoinRoot.mk (X^N : A[X]) P) =
      AdjoinRoot.mk (X^N : A'[X]) (P.map f.toRingHom) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_X,
      map_mul, map_pow, hx, map_mul, map_pow, AdjoinRoot.mk_X]
    exact congrArg (fun b => b * AdjoinRoot.root (X^N : A'[X]) ^ n) (hc a)

theorem trace_root_deriv_base (z : AdjoinRoot (X^N : A[X])) :
    traceRootDeriv hN' (g z) = g (traceRootDeriv hN z) := by
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_root_deriv_mk, trace_trunc_base_mk f g hc hx,
      trace_trunc_base_mk f g hc hx, trace_root_deriv_mk, derivative_map]

theorem trace_trunc_form_base (u : B →ₐ[R] AdjoinRoot (X^N : A[X])) (w : Ω[B⁄R]) :
    traceTruncForm hN' (g.comp u) w = g (traceTruncForm hN u w) := by
  refine kahler_add_ext (traceTruncForm hN' (g.comp u))
    (g.toLinearMap.comp (traceTruncForm hN u)) ?_ w
  intro x y
  change traceTruncForm hN' (g.comp u) (x • D R B y) =
    g (traceTruncForm hN u (x • D R B y))
  rw [trace_trunc_form_pair, trace_trunc_form_pair, AlgHom.comp_apply,
    AlgHom.comp_apply, trace_root_deriv_base hN hN' f g hc hx, map_mul]

end Q484.Crystal
