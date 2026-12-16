import Q484.Crystal.TraceRingPoint
import Q484.Crystal.TraceRingGen

namespace Q484.Crystal
open MvPolynomial WeierstrassCurve.Affine

theorem trace_ring_faithful {B L : Type*} [CommRing B] [Field L] (i : B →+* L)
    (Z : WeierstrassCurve.Affine B) (E : WeierstrassCurve L) [E.IsElliptic]
    (he : E = Z.map i)
    (f : Z.CoordinateRing →+* L) (hf : ∀ z, f (algebraMap B Z.CoordinateRing z) = i z)
    (g : Z.CoordinateRing →+* L) (hg : ∀ z, g (algebraMap B Z.CoordinateRing z) = i z)
    (h : traceRingPoint i Z E he f hf = traceRingPoint i Z E he g hg) : f = g := by
  have e : f ∘ traceRingCoords Z = g ∘ traceRingCoords Z := by
    rw [trace_ring_point_coords i Z E he f hf, trace_ring_point_coords i Z E he g hg, h]
  have coords (b : Bool) : f (traceRingCoords Z b) = g (traceRingCoords Z b) :=
    congrFun e b
  apply RingHom.ext
  intro d
  obtain ⟨H,rfl⟩ := trace_ring_gen Z d
  induction H using MvPolynomial.induction_on with
  | C a => rw [aeval_C,hf,hg]
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X P b hp => rw [map_mul,aeval_X,map_mul,map_mul,hp,coords]

end Q484.Crystal
