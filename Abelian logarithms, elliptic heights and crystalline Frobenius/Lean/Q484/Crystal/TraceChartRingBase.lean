import Q484.Crystal.TraceCanonicalChart

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial
universe u
set_option maxHeartbeats 2000000
variable {B L : Type u} [CommRing B] [Field L]
    (i : B →+* L) (Z : WeierstrassCurve.Affine B)

theorem trace_chart_map_scalar (a : B) :
    CoordinateRing.map Z i (algebraMap B Z.CoordinateRing a) =
      algebraMap L (Z.map i).CoordinateRing (i a) := by
  rw [IsScalarTower.algebraMap_apply B B[X] Z.CoordinateRing,
    IsScalarTower.algebraMap_apply L L[X] (Z.map i).CoordinateRing]
  change CoordinateRing.map Z i (algebraMap B[X] Z.CoordinateRing (C a)) =
    algebraMap L[X] (Z.map i).CoordinateRing (C (i a))
  have h := CoordinateRing.map_smul (W' := Z) i (C a) 1
  rw [map_C,map_one,Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h
  exact h

theorem trace_chart_map_coord (b : Bool) :
    CoordinateRing.map Z i (traceRingCoords Z b) = traceRingCoords (Z.map i) b := by
  cases b
  · change CoordinateRing.map Z i (CoordinateRing.mk Z (C X)) =
      CoordinateRing.mk (Z.map i) (C X)
    rw [CoordinateRing.map_mk,map_C]
    exact congrArg (fun q : L[X] => CoordinateRing.mk (Z.map i) (C q)) (Polynomial.map_X i)
  · change CoordinateRing.map Z i (CoordinateRing.mk Z X) =
      CoordinateRing.mk (Z.map i) X
    rw [CoordinateRing.map_mk,map_X]

theorem trace_chart_ring_base_change (E : WeierstrassCurve L) [E.IsElliptic]
    (he : E = Z.map i) (he' : E = (Z.map i).map (RingHom.id L))
    (g : (Z.map i).CoordinateRing →+* L)
    (hg : ∀ z, g (algebraMap L (Z.map i).CoordinateRing z) = RingHom.id L z) :
    ∃ hf : ∀ z, g.comp (CoordinateRing.map Z i) (algebraMap B Z.CoordinateRing z) = i z,
      traceRingPoint (RingHom.id L) (Z.map i) E he' g hg =
        traceRingPoint i Z E he (g.comp (CoordinateRing.map Z i)) hf := by
  have hf (a : B) : g.comp (CoordinateRing.map Z i) (algebraMap B Z.CoordinateRing a) = i a := by
    rw [RingHom.comp_apply,trace_chart_map_scalar,hg]
    rfl
  refine ⟨hf,?_⟩
  unfold traceRingPoint
  rw [Point.some.injEq]
  constructor
  · rw [RingHom.comp_apply,trace_chart_map_coord]
  · rw [RingHom.comp_apply,trace_chart_map_coord]

end Q484.Crystal
