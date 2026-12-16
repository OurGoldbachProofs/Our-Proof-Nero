import Q484.Crystal.TraceTransportAtlasLocalCharts
import Q484.Crystal.TraceTransportAtlasCover
import Q484.Crystal.TraceTransportPathAtlasUBase
import Q484.Crystal.TraceTransportAtlasCharts
import Q484.Crystal.TraceTransportChartSection

namespace Q484.Crystal
open Polynomial WeierstrassCurve TrivSqZeroExt KaehlerDifferential
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Module Aᵐᵒᵖ (KaehlerDifferential R A)] [IsCentralScalar A (KaehlerDifferential R A)] [IsScalarTower R Aᵐᵒᵖ (KaehlerDifferential R A)]
  {I : Ideal A} {D₀ : Ideal R} {N : ℕ} {J : Type*}

set_option maxHeartbeats 2400000 in
theorem trace_transport_primitive_u_local (W : WeierstrassCurve.Affine R)
    (C : Type u) [CommRing C] [Algebra R C] [Algebra W.CoordinateRing C]
    [IsScalarTower R W.CoordinateRing C] [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (g : DividedPowers D₀) (h : DividedPowers I)
    (hb : I = D₀.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (pos : 0 < N) (hN : (N : A) = 0)
    (x y a b : J → A) (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (base : ∀ i, (W.map (algebraMap R A)).Equation (x i) (y i))
    (bez : ∀ i, let V := W.map (algebraMap R A)
      a i*(V.a₁*y i-(3*(x i)^2+2*V.a₂*x i+V.a₄))+b i*(2*y i+V.a₁*x i+V.a₃) = 1)
    (units : ∀ i, IsUnit (y i)) :
    ∃ (E : PrimitiveSystem R C A J) (Q : TraceChartSystem E I h pos hN),
      ∀ i, Q.atlas.f i (algebraMap W.CoordinateRing C (AdjoinRoot.of W.polynomial X)) = x i ∧
        Q.atlas.f i (algebraMap W.CoordinateRing C (AdjoinRoot.root W.polynomial)) = y i := by
  obtain ⟨P,px,py,pe,hp⟩ :=
    trace_transport_path_atlas_u W h pos hN x y a b hx hy base bez
  have hN' : (N : TrivSqZeroExt A (KaehlerDifferential R A)) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (traceChartSection R A false) hN
  let lift := fun (z : J → A) (i : Bool × J) => traceChartSection R A i.1 (z i.2)
  obtain ⟨Q,qx,qy,qe,hq⟩ := trace_transport_path_atlas_u W (splitPD h (KaehlerDifferential R A)) pos hN'
    (lift x) (lift y) (lift a) (lift b) (trace_chart_diff R A I x hx) (trace_chart_diff R A I y hy)
    (fun i => trace_transport_u_map W (traceChartSection R A i.1) _ _ (base i.2))
    (fun i => trace_transport_u_bez_map W (traceChartSection R A i.1) _ _ _ _ (bez i.2))
  have maps (c : Bool) (i : J) :
      Q.f (c,i) = (traceChartSection R A c).comp (P.f i) := by
    apply trace_transport_u_ext W
    · simp only [AlgHom.comp_apply,px,qx,lift]
    · simp only [AlgHom.comp_apply,py,qy,lift]
  have left (i : J) (z : W.CoordinateRing) :
      Q.f (false,i) z = algebraMap A (TrivSqZeroExt A (KaehlerDifferential R A)) (P.f i z) := by
    rw [maps,AlgHom.comp_apply]
    apply TrivSqZeroExt.ext <;> rfl
  have right (i : J) (z : W.CoordinateRing) :
      Q.f (true,i) z = splitGraph (D R A) (P.f i z) := by
    rw [maps,AlgHom.comp_apply]
    rfl
  have tiny (i : J) : (Q.ev (false,i) (true,i) (AdjoinRoot.root _)).fst = 0 := by
    rw [qe]
    exact trace_chart_tiny R A (x i) (y i) (lift a (false,i)) (lift b (false,i))
  have paths (c : Bool) := trace_transport_path_atlas_u_base W P Q
    (traceChartSection R A c) (fun i => (c,i)) x y a b base bez hp (fun i => hq (c,i))
  have coords (c : Bool) (i j : J) :
      traceChartSection R A c (P.ev i j (AdjoinRoot.root _)) =
        Q.ev (c,i) (c,j) (AdjoinRoot.root _) := by
    rw [pe,qe]
    exact trace_chart_coord R A (x i) (y i) (x j) (y j) (a i) (b i) c
  have hu (i : J) : IsUnit (P.f i (AdjoinRoot.root W.polynomial)) := by
    rw [py]
    exact units i
  obtain ⟨E,ef,ei,ep⟩ := P.primitive_of_localized_charts h pos hN Q hN' left right tiny g hb pd
    (paths false) (paths true) (coords false) (coords true) C (AdjoinRoot.root W.polynomial) hu
  refine ⟨E,⟨P.localize C (AdjoinRoot.root W.polynomial) hu,ef,ei,ep⟩, fun i => ?_⟩
  exact ⟨(P.localize_f C _ hu i _).trans (px i), (P.localize_f C _ hu i _).trans (py i)⟩

end Q484.Crystal

