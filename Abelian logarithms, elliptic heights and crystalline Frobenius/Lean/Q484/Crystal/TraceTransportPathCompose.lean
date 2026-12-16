import Q484.Crystal.KahlerPrimitiveCompose
import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B U S : Type u} [CommRing R] [CommRing B] [CommRing U] [CommRing S]
  [Algebra R B] [Algebra R U] [Algebra R S] {L J : Type*}
  {E : PrimitiveSystem R B U L} {F : PrimitiveSystem R U S J}
  {I : Ideal U} {K : Ideal S} {h : DividedPowers I} {d : DividedPowers K}
  {N : ℕ} {pos : 0 < N} {hN : (N : U) = 0} {hN' : (N : S) = 0}
  (P : TraceChartSystem E I h pos hN) (Q : TraceChartSystem F K d pos hN')

include P in
theorem TraceChartSystem.form_pull (j : L) (v : U →ₐ[R] AdjoinRoot (X^N : S[X]))
    (w : Ω[B⁄R]) :
    traceTruncForm hN' v (E.pull j w) = traceTruncForm hN' (v.comp (E.f j)) w := by
  refine kahler_add_ext ((traceTruncForm hN' v).comp (E.pull j))
    (traceTruncForm hN' (v.comp (E.f j))) ?_ w
  intro x y
  rw [LinearMap.comp_apply, P.pair, trace_trunc_form_pair, trace_trunc_form_pair,
    P.ef, AlgHom.comp_apply, AlgHom.comp_apply]

theorem TraceChartSystem.path_compose (i j : L) (k m : J)
    (hf : h.IsDPMorphism d (F.f k).toRingHom) (w : Ω[B⁄R]) :
    (E.compose F).integral (i,k) (j,m) w =
      tracePathIntegral d pos hN' ((traceTruncBase N (F.f k)).comp (P.atlas.path i))
        0 (F.f k (P.atlas.ev i j (AdjoinRoot.root _))) w +
      tracePathIntegral d pos hN' ((Q.atlas.path k).comp (E.f j))
        0 (Q.atlas.ev k m (AdjoinRoot.root _)) w := by
  change F.f k (E.integral i j w) + F.integral k m (E.pull j w) = _
  rw [P.ei, Q.ei]
  unfold TracePathAtlas.integral
  rw [trace_path_integral_base h d pos hN hN' (F.f k) (traceTruncBase N (F.f k))
    hf (trace_trunc_base_c N (F.f k)) (trace_trunc_base_x N (F.f k))
    I.zero_mem (P.atlas.mem i j), map_zero]
  simp only [tracePathIntegral, LinearMap.comp_apply, P.form_pull (hN' := hN')]

end Q484.Crystal
