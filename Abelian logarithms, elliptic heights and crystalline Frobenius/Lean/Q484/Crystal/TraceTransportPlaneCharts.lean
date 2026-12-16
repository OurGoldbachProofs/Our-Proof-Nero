import Q484.Crystal.TraceTransportPrimitiveU
import Q484.Crystal.TraceTransportInfinityGraph
import Q484.Crystal.TraceTransportAtlasCover
namespace Q484.Crystal
open Polynomial TrivSqZeroExt KaehlerDifferential
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Module Aᵐᵒᵖ (KaehlerDifferential R A)] [IsCentralScalar A (KaehlerDifferential R A)] [IsScalarTower R Aᵐᵒᵖ (KaehlerDifferential R A)]
  {I : Ideal A} {D₀ : Ideal R} {N : ℕ} {J : Type*}

local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "S" => AdjoinRoot.root (X^N : A[X])

set_option maxHeartbeats 2400000 in
theorem trace_transport_chart_u (W : WeierstrassCurve.Affine R)
    (g : DividedPowers D₀) (h : DividedPowers I)
    (hb : I = D₀.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (pos : 0 < N) (hN : (N : A) = 0)
    (x y a b : J → A) (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (base : ∀ i, (W.map (algebraMap R A)).Equation (x i) (y i))
    (bez : ∀ i, let V := W.map (algebraMap R A)
      a i*(V.a₁*y i-(3*(x i)^2+2*V.a₂*x i+V.a₄))+b i*(2*y i+V.a₁*x i+V.a₃) = 1) :
    ∃ (E : PrimitiveSystem R W.CoordinateRing A J) (P : TraceChartSystem E I h pos hN),
      (∀ i, P.atlas.f i (AdjoinRoot.of W.polynomial X) = x i ∧
        P.atlas.f i (AdjoinRoot.root W.polynomial) = y i) ∧
      ∀ i, ι (b i)*(P.atlas.path i (AdjoinRoot.of W.polynomial X)-ι (x i))-
        ι (a i)*(P.atlas.path i (AdjoinRoot.root W.polynomial)-ι (y i)) = S := by
  obtain ⟨P,E,ef,ei,px,py,_,hp,ep⟩ :=
    trace_transport_primitive_u W g h hb pd pos hN x y a b hx hy base bez
  refine ⟨E,⟨P,ef,ei,ep⟩,fun i => ⟨px i,py i⟩,?_⟩
  intro i
  obtain ⟨p,_,_,ex,ey,_,e⟩ := hp i
  change ι (b i)*(P.path i (AdjoinRoot.of W.polynomial X)-ι (x i))-
    ι (a i)*(P.path i (AdjoinRoot.root W.polynomial)-ι (y i)) = S
  rw [ex,ey,add_sub_cancel_left,add_sub_cancel_left,e]

set_option maxHeartbeats 3000000 in
theorem trace_transport_chart_v (W : WeierstrassCurve.Affine R)
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (g : DividedPowers D₀) (ideal : I = D₀.map (algebraMap R A))
    (pd : g.IsDPMorphism h (algebraMap R A))
    (x z a b : J → A) (hx : ∀ i j, x i-x j ∈ I) (hz : ∀ i j, z i-z j ∈ I)
    (base : ∀ i, pdInfinityEq W (x i) (z i) = 0)
    (bez : ∀ i, a i*pdInfinityFx W (x i) (z i)+b i*pdInfinityFz W (x i) (z i) = 1) :
    ∃ (E : PrimitiveSystem R (pdInfinityRing W) A J) (P : TraceChartSystem E I h pos hN),
      (∀ i, P.atlas.f i (AdjoinRoot.of (pdInfinityPolynomial W) X) = x i ∧
        P.atlas.f i (AdjoinRoot.root (pdInfinityPolynomial W)) = z i) ∧
      ∀ i, ι (b i)*(P.atlas.path i (AdjoinRoot.of (pdInfinityPolynomial W) X)-ι (x i))-
        ι (a i)*(P.atlas.path i (AdjoinRoot.root (pdInfinityPolynomial W))-ι (z i)) = S := by
  obtain ⟨P,E,hP,_,_,tP,ef,ei,ep⟩ :=
    trace_infinity_atlas_graph W h pos hN g ideal pd x z a b hx hz base bez
  exact ⟨E,⟨P,ef,ei,ep⟩,hP,tP⟩

end Q484.Crystal

