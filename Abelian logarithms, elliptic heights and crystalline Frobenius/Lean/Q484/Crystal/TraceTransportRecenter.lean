import Q484.Crystal.TraceTransportTruncPath

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Ideal A} (h : DividedPowers I)
  {N : ℕ} (pos : 0 < N) (hN : (N : A) = 0)

theorem trace_path_triangle (f : B →ₐ[R] AdjoinRoot (X^N : A[X])) (s t u : A) :
    tracePathIntegral h pos hN f s u =
      tracePathIntegral h pos hN f s t + tracePathIntegral h pos hN f t u := by
  apply LinearMap.ext
  intro w
  simp only [tracePathIntegral,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    LinearMap.add_apply]
  rw [trace_trunc_triangle h pos hN s t u,LinearMap.add_apply]

theorem trace_path_recenter (f g : B →ₐ[R] AdjoinRoot (X^N : A[X]))
    (s t : AdjoinRoot (X^N : A[X]) →ₐ[A] A)
    (σ : AdjoinRoot (X^N : A[X]) →ₐ[A] AdjoinRoot (X^N : A[X]))
    (hs : s (AdjoinRoot.root _) ∈ I) (ht : t (AdjoinRoot.root _) ∈ I)
    (eq : (σ.restrictScalars R).comp g = f)
    (zero : s (σ (AdjoinRoot.root _)) = 0)
    (u : A) (hu : u ∈ I) (target : t (σ (AdjoinRoot.root _)) = u) :
    tracePathIntegral h pos hN f 0 (t (AdjoinRoot.root _)) =
      tracePathIntegral h pos hN f 0 (s (AdjoinRoot.root _)) +
      tracePathIntegral h pos hN g 0 u := by
  have a := trace_path_integral_change h pos hN g s t σ hs ht
    (by rw [zero]; exact I.zero_mem) (by rw [target]; exact hu)
  rw [eq,zero,target] at a
  rw [← a]
  exact trace_path_triangle h pos hN f _ _ _

end Q484.Crystal
