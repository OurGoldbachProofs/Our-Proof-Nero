import Mathlib

namespace Q484.Crystal
open Polynomial
variable {R : Type*} [CommRing R] {N : ℕ}

theorem trace_truncated_deriv_mem (hN : (N : R) = 0) (P : R[X])
    (h : P ∈ Ideal.span {(X : R[X]) ^ N}) :
    derivative P ∈ Ideal.span {(X : R[X]) ^ N} := by
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp h
  rw [derivative_mul, derivative_X_pow, hN, map_zero, zero_mul, zero_mul, zero_add]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

private theorem trace_truncated_deriv_kernel (hN : (N : R) = 0) (P : R[X])
    (h : Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ N}) P = 0) :
    Ideal.Quotient.mkₐ R (Ideal.span {(X : R[X]) ^ N}) (derivative' P) = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  exact trace_truncated_deriv_mem hN P h

noncomputable def traceTruncatedDeriv (hN : (N : R) = 0) :
    Derivation R (R[X] ⧸ Ideal.span {(X : R[X]) ^ N})
      (R[X] ⧸ Ideal.span {(X : R[X]) ^ N}) :=
  Derivation.liftOfSurjective (d := derivative')
    (Ideal.Quotient.mkₐ_surjective R (Ideal.span {(X : R[X]) ^ N}))
    (trace_truncated_deriv_kernel hN)

@[simp] theorem trace_truncated_deriv_mk (hN : (N : R) = 0) (P : R[X]) :
    traceTruncatedDeriv hN (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (derivative P) :=
  Derivation.liftOfSurjective_apply (d := derivative')
    (Ideal.Quotient.mkₐ_surjective R (Ideal.span {(X : R[X]) ^ N}))
    (trace_truncated_deriv_kernel hN) P

theorem trace_truncated_deriv_comp (hN : (N : R) = 0) (P Q : R[X]) :
    traceTruncatedDeriv hN (Ideal.Quotient.mk _ (P.comp Q)) =
      Ideal.Quotient.mk _ (derivative Q) * Ideal.Quotient.mk _ ((derivative P).comp Q) := by
  rw [trace_truncated_deriv_mk, derivative_comp, map_mul]

theorem trace_truncated_deriv_aeval (hN : (N : R) = 0) (P : R[X])
    (z : R[X] ⧸ Ideal.span {(X : R[X]) ^ N}) :
    traceTruncatedDeriv hN (aeval z P) =
      aeval z (derivative P) * traceTruncatedDeriv hN z := by
  rw [Derivation.map_aeval, smul_eq_mul]

end Q484.Crystal
