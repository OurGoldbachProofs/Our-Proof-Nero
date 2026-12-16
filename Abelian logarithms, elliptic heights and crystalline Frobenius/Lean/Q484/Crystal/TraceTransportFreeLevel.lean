import Q484.Crystal.TraceTransportCurveLevel
import Q484.Crystal.TraceTransportCurveFree
namespace Q484.Crystal
noncomputable section
open Polynomial KaehlerDifferential
universe u
section FreePlane
variable {R U V S T : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
  [CommRing T] [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Module Uᵐᵒᵖ (KaehlerDifferential R U)] [IsCentralScalar U (KaehlerDifferential R U)] [IsScalarTower R Uᵐᵒᵖ (KaehlerDifferential R U)]
  [Module Vᵐᵒᵖ (KaehlerDifferential R V)] [IsCentralScalar V (KaehlerDifferential R V)] [IsScalarTower R Vᵐᵒᵖ (KaehlerDifferential R V)]
  {L M : Type*} {N : ℕ} {I : Ideal U} {J : Ideal V} {K : Ideal S} {D₀ : Ideal R}

set_option maxHeartbeats 5000000 in
theorem trace_transport_plane_free_level (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
    [Module Sᵐᵒᵖ (KaehlerDifferential R S)] [IsCentralScalar S (KaehlerDifferential R S)] [IsScalarTower R Sᵐᵒᵖ (KaehlerDifferential R S)]
    [Algebra (pdInfinityRing W) T] [IsScalarTower R (pdInfinityRing W) T]
    (g : DividedPowers D₀) [Module.Free R U] [Module.Free R V] [Module.Free R S]
    (lift : ∀ (B : Type u) [CommRing B] [Algebra R B] [Module.Free R B],
      ∃ h : DividedPowers (D₀.map (algebraMap R B)), g.IsDPMorphism h (algebraMap R B))
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0)
    (q : ℕ) (x₀ y₀ : U) (t₀ z₀ : V)
    (compat : algebraMap V S t₀ = algebraMap U S x₀ * algebraMap V S z₀)
    (unit : algebraMap U S y₀ * algebraMap V S z₀ = 1)
    (x y : L → U) (t z : M → V)
    (bu : ∀ i, (W.map (algebraMap R U)).Equation (x i) (y i))
    (bv : ∀ i, pdInfinityEq W (t i) (z i) = 0)
    (left : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R U))
                 r (x i) = r (x₀^q) ∧ r (y i) = r (y₀^q))
    (right : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R V))
                  r (t i) = r (t₀^q) ∧ r (z i) = r (z₀^q)) :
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
      P.realized g (p^n) := by
  intro xx yy tt zz X₀ Y₀ ct cz
  obtain ⟨h,pu⟩ := lift U
  obtain ⟨k,pv⟩ := lift V
  obtain ⟨d,ps⟩ := lift S
  have lu := trace_transport_pd_tower g h d rfl pu ps
  have lv := trace_transport_pd_tower g k d rfl pv ps
  obtain ⟨hu,_⟩ := trace_transport_pd_level U hp hn h
  obtain ⟨hv,_⟩ := trace_transport_pd_level V hp hn k
  obtain ⟨hs,nil⟩ := trace_transport_pd_level S hp hn d
  have mapU : (D₀.map (algebraMap R U)).map (algebraMap U S) ≤ D₀.map (algebraMap R S) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R U S]
  have mapV : (D₀.map (algebraMap R V)).map (algebraMap V S) ≤ D₀.map (algebraMap R S) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R V S]
  obtain ⟨le,ri⟩ := trace_transport_overlap_residue mapU mapV q x₀ y₀ t₀ z₀ compat x y t z left right
  choose a b au using fun i => smooth_partials_coprime (W.map (algebraMap R U)) (bu i)
  have inf (i : M) : pdInfinityEq (W.map (algebraMap R V)) (t i) (z i) = 0 := by
    simpa only [pdInfinityEq, WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply] using bv i
  choose c e av using fun i => trace_transport_inf_smooth (W.map (algebraMap R V)) _ _ (inf i)
  refine trace_transport_plane_overlap (T := T) W g h k d (pow_pos hp.pos n) hu hv hs
    rfl rfl pu pv lu lv x y a b t z c e ?_ ?_ ?_ ?_ bu bv au ?_ rfl ps nil q _ _ _ unit le ri ct cz
  · exact fun i j => Ideal.Quotient.eq.mp ((left i).1.trans (left j).1.symm)
  · exact fun i j => Ideal.Quotient.eq.mp ((left i).2.trans (left j).2.symm)
  · exact fun i j => Ideal.Quotient.eq.mp ((right i).1.trans (right j).1.symm)
  · exact fun i j => Ideal.Quotient.eq.mp ((right i).2.trans (right j).2.symm)
  · intro i
    simpa only [pdInfinityFx,pdInfinityFz, WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply] using av i


end FreePlane

attribute [local instance] traceRightModule traceCentral traceTower
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {L M : Type*}

set_option maxHeartbeats 5000000 in
theorem trace_transport_curve_free_level (A W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (g : DividedPowers D₀) (lift : ∀ (B : Type u) [CommRing B] [Algebra R B] [Module.Free R B],
      ∃ h : DividedPowers (D₀.map (algebraMap R B)), g.IsDPMorphism h (algebraMap R B))
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0)
    (q : ℕ) (x y : L → A.CoordinateRing) (t z : M → pdInfinityRing A)
    (bu : ∀ i, (W.map (algebraMap R A.CoordinateRing)).Equation (x i) (y i))
    (bv : ∀ i, pdInfinityEq W (t i) (z i) = 0)
    (left : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R A.CoordinateRing))
                 r (x i) = r ((traceFrobX A)^q) ∧ r (y i) = r ((traceFrobY A)^q))
    (right : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R (pdInfinityRing A)))
                  r (t i) = r ((traceFrobT A)^q) ∧ r (z i) = r ((traceFrobZ A)^q)) :
    letI := traceTransportOverlapAlgebra A
    letI := trace_transport_overlap_tower A
    letI := traceTransportOverlapAlgebra W
    letI := trace_transport_overlap_tower W
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) L M (L ⊕ M),
      (∀ i, P.left.f i (traceFrobX W) = x i ∧ P.left.f i (traceFrobY W) = y i) ∧
      (∀ i, P.right.f i (traceFrobT W) = t i ∧ P.right.f i (traceFrobZ W) = z i) ∧
      (∀ i j r s, P.homologyMap i j = P.homologyMap r s) ∧
      P.realized g (p^n) := by
  letI := traceTransportOverlapAlgebra A
  letI := trace_transport_overlap_tower A
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_tower W
  letI := trace_transport_curve_free_u A
  letI := trace_transport_curve_free_v A
  letI := trace_transport_curve_free_t A
  exact trace_transport_plane_free_level (S := pdAffineIntersection A) (T := pdAffineIntersection W)
    W g lift hp hn q (traceFrobX A) (traceFrobY A) (traceFrobT A) (traceFrobZ A)
    (trace_transport_overlap_coordinates A).1 (trace_transport_overlap_coordinates A).2
    x y t z bu bv left right (trace_transport_overlap_coordinates W).1
    (trace_transport_overlap_coordinates W).2

end
end Q484.Crystal

