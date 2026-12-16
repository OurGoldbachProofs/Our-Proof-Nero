import Q484.Crystal.TraceTransportInfinityBase
import Q484.Crystal.TraceTransportAtlasCharts
import Q484.Crystal.TraceTransportChartSection

namespace Q484.Crystal
open Polynomial TrivSqZeroExt KaehlerDifferential
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]] [IsScalarTower R Aᵐᵒᵖ Ω[A⁄R]]
  {I : Ideal A} {N : ℕ} {J : Type*} {D₀ : Ideal R}

set_option maxHeartbeats 3000000 in
theorem trace_infinity_atlas_graph (W : WeierstrassCurve.Affine R)
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (g : DividedPowers D₀) (ideal : I = D₀.map (algebraMap R A))
    (pd : g.IsDPMorphism h (algebraMap R A))
    (x z a b : J → A) (hx : ∀ i j, x i-x j ∈ I) (hz : ∀ i j, z i-z j ∈ I)
    (base : ∀ i, pdInfinityEq W (x i) (z i) = 0)
    (bez : ∀ i, a i*pdInfinityFx W (x i) (z i)+b i*pdInfinityFz W (x i) (z i) = 1) :
    ∃ (P : TracePathAtlas R A (pdInfinityRing W) I N J) (E : PrimitiveSystem R (pdInfinityRing W) A J),
      (∀ i, P.f i (AdjoinRoot.of (pdInfinityPolynomial W) X) = x i ∧
        P.f i (AdjoinRoot.root (pdInfinityPolynomial W)) = z i) ∧
      (∀ i j, P.ev i j (AdjoinRoot.root _) = b i*(x j-x i)-a i*(z j-z i)) ∧
      (∀ i, P.path i (AdjoinRoot.of (pdInfinityPolynomial W) X) -
          algebraMap A (AdjoinRoot (X^N : A[X])) (x i) ∈ Ideal.span {AdjoinRoot.root (X^N : A[X])} ∧
        P.path i (AdjoinRoot.root (pdInfinityPolynomial W)) -
          algebraMap A (AdjoinRoot (X^N : A[X])) (z i) ∈ Ideal.span {AdjoinRoot.root (X^N : A[X])}) ∧
      (∀ i, let c := algebraMap A (AdjoinRoot (X^N : A[X]));
            c (b i)*(P.path i (AdjoinRoot.of (pdInfinityPolynomial W) X)-c (x i))-
              c (a i)*(P.path i (AdjoinRoot.root (pdInfinityPolynomial W))-c (z i)) =
              AdjoinRoot.root (X^N : A[X])) ∧
      E.f = P.f ∧ E.integral = P.integral h pos hN ∧
      ∀ i v w, E.pull i (v • D R (pdInfinityRing W) w) = P.f i v • D R A (P.f i w) := by
  have hn : (N : TrivSqZeroExt A Ω[A⁄R]) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap A (TrivSqZeroExt A Ω[A⁄R])) hN
  let lift := fun (y : J → A) (j : Bool × J) => traceChartSection R A j.1 (y j.2)
  have he (j : Bool × J) : pdInfinityEq W (lift x j) (lift z j) = 0 := by
    simpa only [lift,pdInfinityEq,map_sub,map_mul,map_pow,map_add,map_zero,AlgHom.commutes]
      using congrArg (traceChartSection R A j.1) (base j.2)
  have hb (j : Bool × J) : lift a j*pdInfinityFx W (lift x j) (lift z j)+
      lift b j*pdInfinityFz W (lift x j) (lift z j) = 1 := by
    simpa only [lift,pdInfinityFx,pdInfinityFz,map_sub,map_mul,map_pow,map_add,map_one,
      map_ofNat,AlgHom.commutes] using congrArg (traceChartSection R A j.1) (bez j.2)
  obtain ⟨P,hP,eP,mP,tP⟩ := trace_transport_infinity_atlas W h pos hN x z a b hx hz base bez
  obtain ⟨Q,hQ,eQ,mQ,tQ⟩ := trace_transport_infinity_atlas W (splitPD h Ω[A⁄R]) pos hn
    (lift x) (lift z) (lift a) (lift b) (trace_chart_diff R A I x hx)
    (trace_chart_diff R A I z hz) he hb
  have points (d : Bool) (i : J) :
      Q.f (d,i) = (traceChartSection R A d).comp (P.f i) := by
    apply trace_infinity_ext W
    · rw [AlgHom.comp_apply,(hP i).1,(hQ (d,i)).1] <;> rfl
    · rw [AlgHom.comp_apply,(hP i).2,(hQ (d,i)).2] <;> rfl
  have paths (d : Bool) (i : J) :
      (traceTruncBase N (traceChartSection R A d)).comp (P.path i) = Q.path (d,i) :=
    trace_infinity_path_base N W (traceChartSection R A d) (x i) (z i) (a i) (b i)
      (he (d,i)) (hb (d,i)) (P.path i) (Q.path (d,i)) (mP i) (tP i) (mQ (d,i)) (tQ (d,i))
  have coords (d : Bool) (i j : J) :
      traceChartSection R A d (P.ev i j (AdjoinRoot.root _)) = Q.ev (d,i) (d,j) (AdjoinRoot.root _) := by
    rw [eP,eQ]
    exact trace_chart_coord R A _ _ _ _ _ _ d
  have tiny (i : J) : (Q.ev (false,i) (true,i) (AdjoinRoot.root _)).fst = 0 := by
    rw [eQ]
    exact trace_chart_tiny R A (x i) (z i) (lift a (false,i)) (lift b (false,i))
  obtain ⟨E,hE⟩ := P.primitive_of_charts h pos hN Q hn
    (fun i w => DFunLike.congr_fun (points false i) w) (fun i w => DFunLike.congr_fun (points true i) w)
    tiny g ideal pd (paths false) (paths true) (coords false) (coords true)
  exact ⟨P,E,hP,eP,mP,tP,hE⟩

end Q484.Crystal


