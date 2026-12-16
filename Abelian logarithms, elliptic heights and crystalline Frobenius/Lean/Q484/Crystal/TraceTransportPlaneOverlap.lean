import Q484.Crystal.TraceTransportPlaneCover
import Q484.Crystal.TraceTransportPrimitiveULocal
import Q484.Crystal.TraceTransportOverlapPoints
import Q484.Crystal.TraceTransportOverlapBezout
import Q484.Crystal.TraceTransportPlaneCharts
import Q484.Crystal.TraceTransportInfinitySquare
import Q484.Crystal.TraceTransportUSquare
import Q484.Crystal.TraceTransportOpenPoints

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R U V S T : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
  [CommRing T] [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Module Uᵐᵒᵖ (KaehlerDifferential R U)] [IsCentralScalar U (KaehlerDifferential R U)] [IsScalarTower R Uᵐᵒᵖ (KaehlerDifferential R U)]
  [Module Vᵐᵒᵖ (KaehlerDifferential R V)] [IsCentralScalar V (KaehlerDifferential R V)] [IsScalarTower R Vᵐᵒᵖ (KaehlerDifferential R V)]
  {L M : Type*} {N : ℕ} {I : Ideal U} {J : Ideal V} {K : Ideal S} {D₀ : Ideal R}

set_option maxHeartbeats 5000000 in
theorem trace_transport_plane_overlap (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
    [Module Sᵐᵒᵖ (KaehlerDifferential R S)] [IsCentralScalar S (KaehlerDifferential R S)] [IsScalarTower R Sᵐᵒᵖ (KaehlerDifferential R S)]
    [Algebra (pdInfinityRing W) T] [IsScalarTower R (pdInfinityRing W) T]
    (g : DividedPowers D₀) (h : DividedPowers I) (k : DividedPowers J) (d : DividedPowers K)
    (pos : 0 < N) (hu : (N : U) = 0) (hv : (N : V) = 0) (hs : (N : S) = 0)
    (iu : I = D₀.map (algebraMap R U)) (iv : J = D₀.map (algebraMap R V))
    (pu : g.IsDPMorphism h (algebraMap R U)) (pv : g.IsDPMorphism k (algebraMap R V))
    (lu : h.IsDPMorphism d (algebraMap U S)) (lv : k.IsDPMorphism d (algebraMap V S))
    (x y a b : L → U) (t z c e : M → V)
    (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (ht : ∀ i j, t i-t j ∈ J) (hz : ∀ i j, z i-z j ∈ J)
    (bu : ∀ i, (W.map (algebraMap R U)).Equation (x i) (y i))
    (bv : ∀ i, pdInfinityEq W (t i) (z i) = 0)
    (au : ∀ i, let A := W.map (algebraMap R U)
      a i*(A.a₁*y i-(3*(x i)^2+2*A.a₂*x i+A.a₄))+b i*(2*y i+A.a₁*x i+A.a₃) = 1)
    (av : ∀ i, c i*pdInfinityFx W (t i) (z i)+e i*pdInfinityFz W (t i) (z i) = 1)
    (ks : K = D₀.map (algebraMap R S)) (ps : g.IsDPMorphism d (algebraMap R S))
    (nil : ∀ r ∈ K, IsNilpotent r) (q : ℕ) (x₀ y₀ z₀ : S) (unit : y₀*z₀ = 1)
    (left : ∀ i, Ideal.Quotient.mk K (algebraMap U S (x i)) = Ideal.Quotient.mk K (x₀^q) ∧
      Ideal.Quotient.mk K (algebraMap U S (y i)) = Ideal.Quotient.mk K (y₀^q))
    (right : ∀ i, Ideal.Quotient.mk K (algebraMap V S (t i)) = Ideal.Quotient.mk K ((x₀*z₀)^q) ∧
      Ideal.Quotient.mk K (algebraMap V S (z i)) = Ideal.Quotient.mk K (z₀^q)) :
    let xx := AdjoinRoot.of W.polynomial X
    let yy := AdjoinRoot.root W.polynomial
    let tt := AdjoinRoot.of (pdInfinityPolynomial W) X
    let zz := AdjoinRoot.root (pdInfinityPolynomial W)
    let X₀ := algebraMap W.CoordinateRing T xx
    let Y₀ := algebraMap W.CoordinateRing T yy
    algebraMap (pdInfinityRing W) T tt = X₀ * algebraMap (pdInfinityRing W) T zz →
    Y₀ * algebraMap (pdInfinityRing W) T zz = 1 →
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) T U V S L M (L ⊕ M),
      (∀ i, P.left.f i xx = x i ∧ P.left.f i yy = y i) ∧
      (∀ i, P.right.f i tt = t i ∧ P.right.f i zz = z i) ∧
      (∀ i j r s, P.homologyMap i j = P.homologyMap r s) ∧
      P.realized g N := by
  intro xx yy tt zz X₀ Y₀ ct cz
  have eqv (i : M) : pdInfinityEq (W.map (algebraMap R S))
      (algebraMap V S (t i)) (algebraMap V S (z i)) = 0 := by
    simpa only [pdInfinityEq, WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply, map_add, map_sub,
      map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply R V S]
      using congrArg (algebraMap V S) (bv i)
  obtain ⟨u,v,w,base,inv,dx,dy,le,ri⟩ := trace_transport_overlap_points K nil
    (W.map (algebraMap R S)) q x₀ y₀ z₀ unit
    (fun i => algebraMap U S (x i)) (fun i => algebraMap U S (y i))
    (fun i => algebraMap V S (t i)) (fun i => algebraMap V S (z i))
    (fun i => ⟨trace_transport_u_map W (IsScalarTower.toAlgHom R U S) _ _ (bu i),left i⟩)
    (fun i => ⟨eqv i,right i⟩)
  choose A B bez using fun i => smooth_partials_coprime (W.map (algebraMap R S)) (base i)
  obtain ⟨F,Q,vals⟩ := trace_transport_primitive_u_local W T g d ks ps pos hs
    u v A B (fun i j => dx j i) (fun i j => dy j i) base bez
    (fun i => ⟨⟨v i, w i, inv i, (mul_comm _ _).trans (inv i)⟩, rfl⟩)
  exact trace_transport_plane_cover (T := T) W g h k d pos hu hv hs iu iv pu pv lu lv
    x y a b t z c e hx hy ht hz bu bv au av ks ps Q u v w inv le ri ct cz vals

end Q484.Crystal


