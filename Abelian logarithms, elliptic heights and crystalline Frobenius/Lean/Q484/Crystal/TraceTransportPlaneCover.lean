import Q484.Crystal.TraceTransportRealized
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
theorem trace_transport_plane_cover (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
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
    {F : PrimitiveSystem R T S (L ⊕ M)} (Q : TraceChartSystem F K d pos hs)
    (u v w : L ⊕ M → S) (inv : ∀ j, v j*w j = 1)
    (left : ∀ i, u (.inl i) = algebraMap U S (x i) ∧ v (.inl i) = algebraMap U S (y i))
    (right : ∀ i, u (.inr i)*w (.inr i) = algebraMap V S (t i) ∧ w (.inr i) = algebraMap V S (z i)) :
    let xx := AdjoinRoot.of W.polynomial X
    let yy := AdjoinRoot.root W.polynomial
    let tt := AdjoinRoot.of (pdInfinityPolynomial W) X
    let zz := AdjoinRoot.root (pdInfinityPolynomial W)
    let X₀ := algebraMap W.CoordinateRing T xx
    let Y₀ := algebraMap W.CoordinateRing T yy
    algebraMap (pdInfinityRing W) T tt = X₀ * algebraMap (pdInfinityRing W) T zz →
    Y₀ * algebraMap (pdInfinityRing W) T zz = 1 →
    (∀ j, Q.atlas.f j X₀ = u j ∧ Q.atlas.f j Y₀ = v j) →
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) T U V S L M (L ⊕ M),
      (∀ i, P.left.f i xx = x i ∧ P.left.f i yy = y i) ∧
      (∀ i, P.right.f i tt = t i ∧ P.right.f i zz = z i) ∧
      (∀ i j r s, P.homologyMap i j = P.homologyMap r s) ∧
      P.realized g N := by
  intro xx yy tt zz X₀ Y₀ ct cz vals
  obtain ⟨E,P,ep,cp⟩ := trace_transport_chart_u W g h iu pu pos hu x y a b hx hy bu au
  obtain ⟨G,A,ea,ca⟩ := trace_transport_chart_v W k pos hv g iv pv t z c e ht hz bv av
  obtain ⟨hl⟩ := trace_chart_square_u W P Q Sum.inl lu a b
    (fun i => by simp only [(ep i).1,(ep i).2]; exact au i)
    (fun i => by rw [(ep i).1,(ep i).2]; exact cp i)
    (fun i => by rw [(ep i).1,(ep i).2]; exact ⟨(vals _).1.trans (left i).1,(vals _).2.trans (left i).2⟩)
  have pts := trace_transport_open_points A.atlas Q.atlas Sum.inr tt zz X₀ Y₀ ct cz u v w vals inv
    (fun i => by dsimp only [tt,zz]; rw [(ea i).1,(ea i).2]; exact right i)
  obtain ⟨hr⟩ := trace_infinity_square W A Q Sum.inr lv c e
    (fun i => by rw [(ea i).1,(ea i).2]; exact av i)
    (fun i => by rw [(ea i).1,(ea i).2]; exact ca i) pts
  let H := PrimitiveCover.ofTraceCharts hl hr
  refine ⟨H,?_,?_,(fun i j r s => H.homology_independent r s i j),?_⟩
  · change ∀ i, E.f i xx = x i ∧ E.f i yy = y i
    rw [P.ef]
    exact ep
  · change ∀ i, G.f i tt = t i ∧ G.f i zz = z i
    rw [A.ef]
    exact ea

  · refine ⟨?_,?_,K,d,pos,hs,ks,ps,⟨Q⟩⟩
    · intro i x y
      change E.pull i (x • D R W.CoordinateRing y) = E.f i x • D R U (E.f i y)
      rw [P.ef]
      exact P.pair i x y
    · intro i x y
      change G.pull i (x • D R (pdInfinityRing W) y) = G.f i x • D R V (G.f i y)
      rw [A.ef]
      exact A.pair i x y

end Q484.Crystal
