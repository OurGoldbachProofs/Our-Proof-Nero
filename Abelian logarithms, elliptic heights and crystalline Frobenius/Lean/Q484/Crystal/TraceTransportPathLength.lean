import Q484.Crystal.TraceTransportPathProject
import Q484.Crystal.TraceTransportTruncPath

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {I : Ideal A} (h : DividedPowers I)
    {N M : ℕ} (le : N ≤ M) (pos : 0 < N) (hN : (N : A) = 0) (hM : (M : A) = 0)

theorem trace_trunc_integral_project (s : A) (z : AdjoinRoot (X^M : A[X])) :
    traceTruncIntegral h pos hN s (traceTruncProject A le z) =
      traceTruncIntegral h (lt_of_lt_of_le pos le) hM s z := by
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_trunc_project_mk,trace_trunc_integral_mk,trace_trunc_integral_mk]

theorem trace_trunc_between_project (s t : A) (z : AdjoinRoot (X^M : A[X])) :
    traceTruncBetween h pos hN s t (traceTruncProject A le z) =
      traceTruncBetween h (lt_of_lt_of_le pos le) hM s t z := by
  simp only [traceTruncBetween,LinearMap.sub_apply,trace_trunc_integral_project h le pos hN hM]

theorem trace_path_integral_project_all (s t : A)
    (f : B →ₐ[R] AdjoinRoot (X^M : A[X])) (w : Ω[B⁄R]) :
    tracePathIntegral h pos hN (((traceTruncProject A le).restrictScalars R).comp f) s t w =
      tracePathIntegral h (lt_of_lt_of_le pos le) hM f s t w := by
  simp only [tracePathIntegral,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    trace_trunc_form_project le hN hM]
  exact trace_trunc_between_project h le pos hN hM s t _

theorem trace_path_integral_project {s t : A} (_hs : s ∈ I) (_ht : t ∈ I)
    (f : B →ₐ[R] AdjoinRoot (X^M : A[X])) (w : Ω[B⁄R]) :
    tracePathIntegral h pos hN (((traceTruncProject A le).restrictScalars R).comp f) s t w =
      tracePathIntegral h (lt_of_lt_of_le pos le) hM f s t w :=
  trace_path_integral_project_all h le pos hN hM s t f w

end Q484.Crystal
