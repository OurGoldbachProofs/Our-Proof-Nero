import Q484.Crystal.TraceTransportTruncMap
import Q484.Crystal.TraceTransportTruncForms

namespace Q484.Crystal
open Polynomial KaehlerDifferential
noncomputable section
variable {A : Type*} [CommRing A] {I : Ideal A} (h : DividedPowers I)
  {N : ℕ} (pos : 0 < N) (hN : (N : A) = 0)
set_option maxHeartbeats 2000000

theorem trace_trunc_between_change
    (s t : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (σ : AdjoinRoot (X^N : A[X]) →ₐ[A] AdjoinRoot (X^N : A[X]))
    (hs : s (AdjoinRoot.root _) ∈ I) (ht : t (AdjoinRoot.root _) ∈ I)
    (hs' : s (σ (AdjoinRoot.root _)) ∈ I) (ht' : t (σ (AdjoinRoot.root _)) ∈ I)
    (x : AdjoinRoot (X^N : A[X])) :
    traceTruncBetween h pos hN (s (AdjoinRoot.root _)) (t (AdjoinRoot.root _))
      (σ x * traceRootDeriv hN (σ (AdjoinRoot.root _))) =
    traceTruncBetween h pos hN (s (σ (AdjoinRoot.root _))) (t (σ (AdjoinRoot.root _))) x := by
  obtain ⟨G,hg⟩ : ∃ G : A[X], σ (AdjoinRoot.root _) = AdjoinRoot.mk (X^N : A[X]) G := by
    generalize σ (AdjoinRoot.root _) = u
    induction u using AdjoinRoot.induction_on with
    | ih P => exact ⟨P,rfl⟩
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_trunc_map_poly σ P G hg,trace_trunc_between_mk h pos hN hs' ht',
      hg,trace_root_deriv_mk,← map_mul,trace_trunc_between_mk h pos hN hs ht,
      pdIntegral_comp h (I.sub_mem ht hs),trace_trunc_eval_poly,trace_trunc_eval_poly]
    rw [show s (AdjoinRoot.root _) + (t (AdjoinRoot.root _) - s (AdjoinRoot.root _)) =
        t (AdjoinRoot.root _) by abel]

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R A] [Algebra R B]

def tracePathIntegral (pos : 0 < N) (hN : (N : A) = 0)
    (f : B →ₐ[R] AdjoinRoot (X^N : A[X])) (s t : A) : Ω[B⁄R] →ₗ[R] A :=
  ((traceTruncBetween h pos hN s t).restrictScalars R).comp (traceTruncForm hN f)

theorem trace_path_integral_exact (f : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (s t : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (hs : s (AdjoinRoot.root _) ∈ I) (ht : t (AdjoinRoot.root _) ∈ I)
    (x : B) :
    tracePathIntegral h pos hN f (s (AdjoinRoot.root _)) (t (AdjoinRoot.root _))
      (D R B x) = t (f x) - s (f x) := by
  unfold tracePathIntegral
  rw [LinearMap.comp_apply,LinearMap.restrictScalars_apply,trace_trunc_form_D]
  exact trace_trunc_between_exact h pos hN s t hs ht (f x)

theorem trace_path_integral_change (f : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (s t : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (σ : AdjoinRoot (X^N : A[X]) →ₐ[A] AdjoinRoot (X^N : A[X]))
    (hs : s (AdjoinRoot.root _) ∈ I) (ht : t (AdjoinRoot.root _) ∈ I)
    (hs' : s (σ (AdjoinRoot.root _)) ∈ I) (ht' : t (σ (AdjoinRoot.root _)) ∈ I) :
    tracePathIntegral h pos hN ((σ.restrictScalars R).comp f)
      (s (AdjoinRoot.root _)) (t (AdjoinRoot.root _)) =
    tracePathIntegral h pos hN f (s (σ (AdjoinRoot.root _))) (t (σ (AdjoinRoot.root _))) := by
  apply LinearMap.ext
  intro w
  simp only [tracePathIntegral,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    trace_trunc_form_chain hN hN f σ]
  exact trace_trunc_between_change h pos hN s t σ hs ht hs' ht' _

end
end Q484.Crystal
