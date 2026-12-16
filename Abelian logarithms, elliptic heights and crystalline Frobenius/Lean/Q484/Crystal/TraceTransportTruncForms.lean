import Q484.Crystal.TraceTransportTruncatedDeriv
import Q484.Crystal.KahlerPrimitivePD

namespace Q484.Crystal
open Polynomial KaehlerDifferential
noncomputable section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {N M : ℕ}
set_option maxHeartbeats 1000000

abbrev traceRootDeriv (hN : (N : A) = 0) :
    Derivation A (AdjoinRoot (X^N : A[X])) (AdjoinRoot (X^N : A[X])) :=
  traceTruncatedDeriv hN

theorem trace_root_deriv_mk (hN : (N : A) = 0) (P : A[X]) :
    traceRootDeriv hN (AdjoinRoot.mk (X^N : A[X]) P) =
      AdjoinRoot.mk (X^N : A[X]) (derivative P) :=
  trace_truncated_deriv_mk hN P

theorem trace_root_deriv_chain (hN : (N : A) = 0) (hM : (M : A) = 0)
    (σ : AdjoinRoot (X^N : A[X]) →ₐ[A] AdjoinRoot (X^M : A[X]))
    (z : AdjoinRoot (X^N : A[X])) :
    traceRootDeriv hM (σ z) = σ (traceRootDeriv hN z) *
      traceRootDeriv hM (σ (AdjoinRoot.root (X^N : A[X]))) := by
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_root_deriv_mk, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,
      Derivation.map_aeval, smul_eq_mul, aeval_algHom_apply, AdjoinRoot.aeval_eq]

private theorem form_exists {C : Type*} [CommRing C] [Algebra R C]
    (d : Derivation R C C) (f : B →ₐ[R] C) :
    ∃ F : Ω[B⁄R] →ₗ[R] C, ∀ x y : B, F (x • D R B y) = f x * d (f y) := by
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let δ : Derivation R B C := Derivation.mk' (d.toLinearMap.comp f.toLinearMap) (by
    intro x y
    rw [Algebra.smul_def, Algebra.smul_def]
    change d (f (x*y)) = f x * d (f y) + f y * d (f x)
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  refine ⟨δ.liftKaehlerDifferential.restrictScalars R, fun x y => ?_⟩
  rw [LinearMap.restrictScalars_apply, map_smul, δ.liftKaehlerDifferential_comp_D,
    Algebra.smul_def]
  rfl

def traceTruncForm (hN : (N : A) = 0) (f : B →ₐ[R] AdjoinRoot (X^N : A[X])) :
    Ω[B⁄R] →ₗ[R] AdjoinRoot (X^N : A[X]) :=
  (form_exists ((traceRootDeriv hN).restrictScalars R) f).choose

theorem trace_trunc_form_pair (hN : (N : A) = 0) (f : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (x y : B) : traceTruncForm hN f (x • D R B y) = f x * traceRootDeriv hN (f y) :=
  (form_exists ((traceRootDeriv hN).restrictScalars R) f).choose_spec x y

theorem trace_trunc_form_D (hN : (N : A) = 0) (f : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (y : B) : traceTruncForm hN f (D R B y) = traceRootDeriv hN (f y) := by
  simpa using trace_trunc_form_pair hN f 1 y

theorem trace_trunc_form_chain (hN : (N : A) = 0) (hM : (M : A) = 0)
    (f : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (σ : AdjoinRoot (X^N : A[X]) →ₐ[A] AdjoinRoot (X^M : A[X])) (w : Ω[B⁄R]) :
    traceTruncForm hM ((σ.restrictScalars R).comp f) w =
      σ (traceTruncForm hN f w) * traceRootDeriv hM (σ (AdjoinRoot.root (X^N : A[X]))) := by
  rw [mul_comm]
  refine kahler_add_ext (traceTruncForm hM ((σ.restrictScalars R).comp f))
    (traceRootDeriv hM (σ (AdjoinRoot.root (X^N : A[X]))) •
      ((σ.restrictScalars R).toLinearMap.comp (traceTruncForm hN f))) ?_ w
  intro x y
  rw [trace_trunc_form_pair]
  change σ (f x) * traceRootDeriv hM (σ (f y)) =
    traceRootDeriv hM (σ (AdjoinRoot.root (X^N : A[X]))) * σ (traceTruncForm hN f (x • D R B y))
  rw [trace_trunc_form_pair, map_mul, trace_root_deriv_chain hN hM σ (f y)]
  ring

end
end Q484.Crystal
