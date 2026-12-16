import Q484.CrystalFull.TransportIteratedDeriv
import Q484.Crystal.TraceTransportTruncForms

namespace Q484.Crystal
open Polynomial
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (N : ℕ)

theorem transport_coeff_deriv_comm (P : S[X]) :
    transportCoeffDeriv D (derivative P) = derivative (transportCoeffDeriv D P) := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [map_add,map_add,map_add,map_add,h,k]
  | monomial i a =>
    rw [derivative_monomial,transport_coeff_monomial,transport_coeff_monomial,derivative_monomial]
    have e : D (i:S) = 0 := by rw [← map_natCast (algebraMap R S),Derivation.map_algebraMap]
    rw [Derivation.leibniz,e,smul_zero,smul_eq_mul]
    simp [mul_comm]

theorem transport_coeff_truncated :
    ∃ d : Derivation R (AdjoinRoot (X^N : S[X])) (AdjoinRoot (X^N : S[X])),
      ∀ P : S[X], d (AdjoinRoot.mk (X^N : S[X]) P) =
        AdjoinRoot.mk (X^N : S[X]) (transportCoeffDeriv D P) := by
  let f := (Ideal.Quotient.mkₐ S (Ideal.span {(X:S[X])^N})).restrictScalars R
  have sur : Function.Surjective f :=
    Ideal.Quotient.mkₐ_surjective S (Ideal.span {(X:S[X])^N})
  have ker (P : S[X]) (hp : f P = 0) : f (transportCoeffDeriv D P) = 0 := by
    change AdjoinRoot.mk (X^N : S[X]) P = 0 at hp
    obtain ⟨G,rfl⟩ := AdjoinRoot.mk_eq_zero.mp hp
    change AdjoinRoot.mk (X^N : S[X]) (transportCoeffDeriv D (X^N*G)) = 0
    have e : transportCoeffDeriv D (X^N) = 0 := by
      rw [show (X^N : S[X]) = monomial N 1 by simp [← C_mul_X_pow_eq_monomial],
        transport_coeff_monomial,Derivation.map_one_eq_zero,map_zero]
    rw [Derivation.leibniz,e,smul_zero,add_zero,smul_eq_mul,map_mul,AdjoinRoot.mk_self,zero_mul]
  exact ⟨Derivation.liftOfSurjective (d := transportCoeffDeriv D) sur ker,
    fun P => Derivation.liftOfSurjective_apply (d := transportCoeffDeriv D) sur ker P⟩

end Q484.Crystal
