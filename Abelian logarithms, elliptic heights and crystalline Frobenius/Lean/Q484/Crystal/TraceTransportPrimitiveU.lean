import Q484.Crystal.TraceTransportPathAtlasUBase
import Q484.Crystal.TraceTransportAtlasCharts
import Q484.Crystal.TraceTransportChartSection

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
theorem trace_transport_primitive_u (W : WeierstrassCurve.Affine R)
    (g : DividedPowers D₀) (h : DividedPowers I)
    (hb : I = D₀.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (pos : 0 < N) (hN : (N : A) = 0)
    (x y a b : J → A) (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (base : ∀ i, (W.map (algebraMap R A)).Equation (x i) (y i))
    (bez : ∀ i, let V := W.map (algebraMap R A)
      a i*(V.a₁*y i-(3*(x i)^2+2*V.a₂*x i+V.a₄))+b i*(2*y i+V.a₁*x i+V.a₃) = 1) :
    ∃ (P : TracePathAtlas R A W.CoordinateRing I N J) (E : PrimitiveSystem R W.CoordinateRing A J),
      E.f = P.f ∧ E.integral = P.integral h pos hN ∧
      (∀ i, P.f i (AdjoinRoot.of W.polynomial X) = x i) ∧
      (∀ i, P.f i (AdjoinRoot.root W.polynomial) = y i) ∧
      (∀ i j, P.ev i j (AdjoinRoot.root _) = b i*(x j-x i)-a i*(y j-y i)) ∧
      (∀ i, ∃ p : T × T, p.1 ∈ Ideal.span {S} ∧ p.2 ∈ Ideal.span {S} ∧
        P.path i (AdjoinRoot.of W.polynomial X) = ι (x i)+p.1 ∧
        P.path i (AdjoinRoot.root W.polynomial) = ι (y i)+p.2 ∧
        ((W.map (algebraMap R A)).map ι).Equation (ι (x i)+p.1) (ι (y i)+p.2) ∧
        ι (b i)*p.1-ι (a i)*p.2 = S) ∧
      ∀ i z w, E.pull i (z • D R W.CoordinateRing w) = P.f i z • D R A (P.f i w) := by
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
    exact DFunLike.congr_fun (maps false i) z
  have right (i : J) (z : W.CoordinateRing) :
      Q.f (true,i) z = splitGraph (D R A) (P.f i z) := by
    exact DFunLike.congr_fun (maps true i) z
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
  obtain ⟨E,ef,ei,ep⟩ := P.primitive_of_charts h pos hN Q hN' left right tiny g hb pd
    (paths false) (paths true) (coords false) (coords true)
  exact ⟨P,E,ef,ei,px,py,pe,hp,ep⟩

end Q484.Crystal



