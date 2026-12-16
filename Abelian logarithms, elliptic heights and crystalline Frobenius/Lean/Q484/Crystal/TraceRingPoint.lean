import Q484.Crystal.TraceTwoOpen
import Q484.Crystal.PDLocEquation

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {B L : Type*} [CommRing B] [Field L] (i : B →+* L)
    (W : WeierstrassCurve.Affine B) (E : WeierstrassCurve L) [E.IsElliptic]

theorem trace_ring_nonsingular (he : E = W.map i)
    (g : W.CoordinateRing →+* L) (hg : ∀ z, g (algebraMap B W.CoordinateRing z) = i z) :
    E.toAffine.Nonsingular (g (traceRingCoords W false)) (g (traceRingCoords W true)) := by
  subst E
  have h := pdLocEquation W W.CoordinateRing
  rw [equation_iff] at h
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  simpa only [WeierstrassCurve.map,map_add,map_mul,map_pow,hg]
    using! congrArg g h

noncomputable def traceRingPoint (he : E = W.map i)
    (g : W.CoordinateRing →+* L) (hg : ∀ z, g (algebraMap B W.CoordinateRing z) = i z) :
    E.toAffine.Point :=
  .some _ _ (trace_ring_nonsingular i W E he g hg)

theorem trace_ring_point_coords (he : E = W.map i)
    (g : W.CoordinateRing →+* L) (hg : ∀ z, g (algebraMap B W.CoordinateRing z) = i z) :
    g ∘ traceRingCoords W = affineCoords E.toAffine (traceRingPoint i W E he g hg) := by
  funext b
  cases b <;> rfl

end Q484.Crystal


