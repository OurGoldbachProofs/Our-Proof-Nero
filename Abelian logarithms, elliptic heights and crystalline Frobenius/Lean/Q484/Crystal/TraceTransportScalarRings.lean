import Q484.Crystal.TraceTransportOverlapTower
import Q484.Crystal.TraceTransportInfinityAtlas
import Q484.Crystal.TraceTransportULift

namespace Q484.Crystal
open Polynomial WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
    (S : Type*) [CommRing S] [Algebra R S]
local notation "W₁" => W.map (algebraMap R S)
local notation "U₁" => WeierstrassCurve.Affine.CoordinateRing W₁
local notation "V₁" => pdInfinityRing W₁
local notation "T₁" => pdAffineIntersection W₁
theorem trace_transport_scalar_u :
    ∃ f : W.CoordinateRing →ₐ[R] U₁,
      f (AdjoinRoot.of W.polynomial X) = AdjoinRoot.of (W₁).polynomial X ∧
      f (AdjoinRoot.root W.polynomial) = AdjoinRoot.root (W₁).polynomial := by
  apply trace_transport_u_lift
  apply trace_transport_u_tower (A := S)
  simpa only [pdLocX,pdLocY,Algebra.algebraMap_self_apply] using pdLocEquation W₁ U₁

theorem trace_transport_scalar_v :
    ∃ g : pdInfinityRing W →ₐ[R] V₁,
      g (AdjoinRoot.of (pdInfinityPolynomial W) X) =
        AdjoinRoot.of (pdInfinityPolynomial W₁) X ∧
      g (AdjoinRoot.root (pdInfinityPolynomial W)) =
        AdjoinRoot.root (pdInfinityPolynomial W₁) := by
  apply trace_infinity_point
  simpa only [pdInfX,pdInfZ,Algebra.algebraMap_self_apply,pdInfinityEq,
    Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
    ← IsScalarTower.algebraMap_apply R S V₁] using pdInfEquation W₁ V₁

set_option maxHeartbeats 2000000 in
theorem trace_transport_scalar_rings :
    ∃ (f : W.CoordinateRing →ₐ[R] U₁) (g : pdInfinityRing W →ₐ[R] V₁)
      (h : pdAffineIntersection W →ₐ[R] T₁),
      f (AdjoinRoot.of W.polynomial X) = AdjoinRoot.of (W₁).polynomial X ∧
      f (AdjoinRoot.root W.polynomial) = AdjoinRoot.root (W₁).polynomial ∧
      g (AdjoinRoot.of (pdInfinityPolynomial W) X) =
        AdjoinRoot.of (pdInfinityPolynomial W₁) X ∧
      g (AdjoinRoot.root (pdInfinityPolynomial W)) =
        AdjoinRoot.root (pdInfinityPolynomial W₁) ∧
      (∀ a, h (algebraMap W.CoordinateRing (pdAffineIntersection W) a) =
        algebraMap U₁ T₁ (f a)) ∧
      ∀ b, h (traceTransportOverlapMap W b) = traceTransportOverlapMap W₁ (g b) := by
  obtain ⟨f,fx,fy⟩ := trace_transport_scalar_u W S
  obtain ⟨g,gt,gz⟩ := trace_transport_scalar_v W S
  let i := ((IsScalarTower.toAlgHom S U₁ T₁).restrictScalars R).comp f
  have hu : IsUnit (i (AdjoinRoot.root W.polynomial)) := by
    change IsUnit (algebraMap U₁ T₁ (f (AdjoinRoot.root W.polynomial)))
    rw [fy]
    exact IsLocalization.map_units T₁
      (⟨_,1,pow_one _⟩ : Submonoid.powers (AdjoinRoot.root (W₁).polynomial))
  let h : pdAffineIntersection W →ₐ[R] T₁ := IsLocalization.Away.liftAlgHom _ hu
  have hl (a : W.CoordinateRing) : h (algebraMap W.CoordinateRing (pdAffineIntersection W) a) =
      algebraMap U₁ T₁ (f a) := by
    change h (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a
    simp [h]
  refine ⟨f,g,h,fx,fy,gt,gz,hl,?_⟩
  let t := AdjoinRoot.of (pdInfinityPolynomial W) X
  let z := AdjoinRoot.root (pdInfinityPolynomial W)
  let t' := AdjoinRoot.of (pdInfinityPolynomial W₁) X
  let z' := AdjoinRoot.root (pdInfinityPolynomial W₁)
  have hx : h (pdLocX W (pdAffineIntersection W)) = pdLocX W₁ T₁ := by
    rw [pdLocX,hl,fx] <;> rfl
  have hy : h (pdLocY W (pdAffineIntersection W)) = pdLocY W₁ T₁ := by
    rw [pdLocY,hl,fy] <;> rfl
  have et : traceTransportOverlapMap W t =
      pdLocX W (pdAffineIntersection W) * traceTransportOverlapMap W z :=
    (pdOverlapIso_coordinates W).2.2.1
  have ez : pdLocY W (pdAffineIntersection W) * traceTransportOverlapMap W z = 1 :=
    (pdOverlapIso_coordinates W).2.2.2
  have et' : traceTransportOverlapMap W₁ t' = pdLocX W₁ T₁ * traceTransportOverlapMap W₁ z' :=
    (pdOverlapIso_coordinates W₁).2.2.1
  have ez' : pdLocY W₁ T₁ * traceTransportOverlapMap W₁ z' = 1 :=
    (pdOverlapIso_coordinates W₁).2.2.2
  have hz : h (traceTransportOverlapMap W z) = traceTransportOverlapMap W₁ z' := by
    have e := congrArg h ez
    rw [map_mul,hy,map_one] at e
    exact (one_mul _).symm.trans (by rw [← ez',mul_comm (pdLocY W₁ T₁),mul_assoc,e,mul_one])
  have he : h.comp (traceTransportOverlapMap W) =
      ((traceTransportOverlapMap W₁).restrictScalars R).comp g := by
    apply trace_infinity_ext
    · change h (traceTransportOverlapMap W t) = traceTransportOverlapMap W₁ (g t)
      rw [et,map_mul,hx,hz,show g t = t' from gt,et']
    · change h (traceTransportOverlapMap W z) = traceTransportOverlapMap W₁ (g z)
      rw [hz,show g z = z' from gz]
  exact fun b => DFunLike.congr_fun he b

end Q484.Crystal



