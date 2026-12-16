import Q484.Crystal.TraceTransportTruncLinear
import Q484.Crystal.TraceTransportTruncatedDeriv

namespace Q484.Crystal
open Polynomial
variable {A : Type*} [CommRing A] {I : Ideal A} (h : DividedPowers I)
  {N : ℕ} (pos : 0 < N) (hN : (N : A) = 0)

theorem trace_trunc_mk_map {B : Type*} [CommRing B] [Algebra A B]
    (f : AdjoinRoot (X^N : A[X]) →ₐ[A] B) (P : A[X]) :
    f (AdjoinRoot.mk (X^N : A[X]) P) =
      aeval (f (AdjoinRoot.root (X^N : A[X]))) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,
      map_mul,map_pow,map_mul,map_pow,aeval_X,aeval_C]
    exact congrArg (fun b => b * f (AdjoinRoot.root (X^N : A[X])) ^ n) (f.commutes a)

theorem trace_trunc_eval_poly (f : AdjoinRoot (X^N : A[X]) →ₐ[A] A) (P : A[X]) :
    f (AdjoinRoot.mk (X^N : A[X]) P) =
      P.eval (f (AdjoinRoot.root (X^N : A[X]))) := by
  rw [trace_trunc_mk_map]
  simp [aeval_def]

theorem trace_trunc_deriv_poly (P : A[X]) :
    traceTruncatedDeriv hN (AdjoinRoot.mk (X^N : A[X]) P) =
      AdjoinRoot.mk (X^N : A[X]) (derivative P) :=
  trace_truncated_deriv_mk hN P

theorem trace_trunc_map_poly
    (f : AdjoinRoot (X^N : A[X]) →ₐ[A] AdjoinRoot (X^N : A[X]))
    (P G : A[X]) (hg : f (AdjoinRoot.root (X^N : A[X])) =
      AdjoinRoot.mk (X^N : A[X]) G) :
    f (AdjoinRoot.mk (X^N : A[X]) P) =
      AdjoinRoot.mk (X^N : A[X]) (P.comp G) := by
  rw [trace_trunc_mk_map,hg]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,hP,hQ,add_comp,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
    rfl

theorem trace_trunc_between_exact (s t : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) ∈ I) (ht : t (AdjoinRoot.root _) ∈ I)
    (x : AdjoinRoot (X^N : A[X])) :
    traceTruncBetween h pos hN (s (AdjoinRoot.root _)) (t (AdjoinRoot.root _))
      (traceTruncatedDeriv hN x) = t x - s x := by
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_trunc_deriv_poly,trace_trunc_between_mk h pos hN hs ht,
      pd_exact h (I.sub_mem ht hs),trace_trunc_eval_poly,trace_trunc_eval_poly]
    rw [show s (AdjoinRoot.root _) + (t (AdjoinRoot.root _) - s (AdjoinRoot.root _)) =
        t (AdjoinRoot.root _) by abel]

end Q484.Crystal
