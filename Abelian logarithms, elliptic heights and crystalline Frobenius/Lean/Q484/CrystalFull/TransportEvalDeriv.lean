import Q484.CrystalFull.TransportCoeffTrunc

namespace Q484.Crystal
open Polynomial
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) {N : ℕ}
local notation "A" => AdjoinRoot (X^N : S[X])
local notation "π" => AdjoinRoot.mk (X^N : S[X])
local notation "t" => AdjoinRoot.root (X^N : S[X])

theorem transport_poly_eval_deriv (x : S) (P : S[X]) :
    D (P.eval x) = (transportCoeffDeriv D P).eval x + (derivative P).eval x * D x := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    simp only [map_add,eval_add,a,b]
    ring
  | monomial i a =>
    rw [transport_coeff_monomial,eval_monomial,eval_monomial,← C_mul_X_pow_eq_monomial,
      derivative_C_mul,derivative_X_pow,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_X,
      Derivation.leibniz,Derivation.leibniz_pow,← Nat.cast_smul_eq_nsmul S]
    simp only [smul_eq_mul]
    ring

theorem transport_trunc_eval (f : A →ₐ[S] S) (P : S[X]) : f (π P) = P.eval (f t) := by
  rw [← AdjoinRoot.aeval_eq,← aeval_algHom_apply,coe_aeval_eq_eval]

theorem transport_trunc_eval_deriv (hN : (N:S) = 0) (d : Derivation R A A)
    (hd : ∀ P : S[X], d (π P) = π (transportCoeffDeriv D P))
    (f : A →ₐ[S] S) (x : A) :
    D (f x) = f (d x) + f (traceRootDeriv hN x) * D (f t) := by
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [hd,trace_root_deriv_mk,transport_trunc_eval,transport_trunc_eval,
      transport_trunc_eval,transport_poly_eval_deriv]

theorem transport_trunc_comm (hN : (N:S) = 0) (d : Derivation R A A)
    (hd : ∀ P : S[X], d (π P) = π (transportCoeffDeriv D P))
    (x : A) : d (traceRootDeriv hN x) = traceRootDeriv hN (d x) := by
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_root_deriv_mk,hd,hd,trace_root_deriv_mk,transport_coeff_deriv_comm]

end Q484.Crystal
