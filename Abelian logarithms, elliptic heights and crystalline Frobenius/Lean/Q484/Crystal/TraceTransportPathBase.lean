import Q484.Crystal.TraceTransportTruncBase
import Q484.Crystal.TraceTransportTruncPath

namespace Q484.Crystal
open Polynomial KaehlerDifferential
variable {A A' R B : Type*} [CommRing A] [CommRing A'] [CommRing R] [CommRing B]
  [Algebra R A] [Algebra R A'] [Algebra R B] {I : Ideal A} {J : Ideal A'}
  (h : DividedPowers I) (k : DividedPowers J)
  {N : ℕ} (pos : 0 < N) (hN : (N : A) = 0) (hN' : (N : A') = 0)
  (f : A →ₐ[R] A') (g : AdjoinRoot (X^N : A[X]) →ₐ[R] AdjoinRoot (X^N : A'[X]))
  (hf : h.IsDPMorphism k f.toRingHom)
  (hc : ∀ a, g (algebraMap A _ a) = algebraMap A' _ (f a))
  (hx : g (AdjoinRoot.root _) = AdjoinRoot.root _)
  {s t : A} (hs : s ∈ I) (ht : t ∈ I)

include hf hc hx hs ht in
theorem trace_trunc_between_base (x : AdjoinRoot (X^N : A[X])) :
    f (traceTruncBetween h pos hN s t x) =
      traceTruncBetween k pos hN' (f s) (f t) (g x) := by
  have hs' : f s ∈ J := hf.1 (Ideal.mem_map_of_mem _ hs)
  have ht' : f t ∈ J := hf.1 (Ideal.mem_map_of_mem _ ht)
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    rw [trace_trunc_base_mk f g hc hx,trace_trunc_between_mk h pos hN hs ht,
      trace_trunc_between_mk k pos hN' hs' ht']
    have e := pdIntegral_baseChange h k f.toRingHom hf (I.sub_mem ht hs) s P
    rw [map_sub] at e
    exact e

include hf hc hx hs ht in
theorem trace_path_integral_base (u : B →ₐ[R] AdjoinRoot (X^N : A[X])) (w : Ω[B⁄R]) :
    f (tracePathIntegral h pos hN u s t w) =
      tracePathIntegral k pos hN' (g.comp u) (f s) (f t) w := by
  simp only [tracePathIntegral,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    trace_trunc_form_base hN hN' f g hc hx u w]
  exact trace_trunc_between_base h k pos hN hN' f g hf hc hx hs ht _

end Q484.Crystal
