import Q484.Crystal.TraceRingPoint

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {B L A : Type*} [CommRing B] [Field L] [CommRing A] [Algebra B A]
    (i : B →+* L) (Z T : WeierstrassCurve.Affine B) [Algebra Z.CoordinateRing A]
    [IsScalarTower B Z.CoordinateRing A] (φ : T.CoordinateRing →ₐ[B] A)
    (E V : WeierstrassCurve L) [E.IsElliptic] [V.IsElliptic]
    (he : E = Z.map i) (hv : V = T.map i) (q : E.toAffine.Point → V.toAffine.Point)

theorem trace_eval_source (f : A →+* L) (hf : ∀ z, f (algebraMap B A z) = i z) :
    ∀ z, (f.comp (algebraMap Z.CoordinateRing A)) (algebraMap B Z.CoordinateRing z) = i z := by
  intro z
  rw [← hf z,IsScalarTower.algebraMap_apply B Z.CoordinateRing A z]
  rfl

theorem trace_eval_target (f : A →+* L) (hf : ∀ z, f (algebraMap B A z) = i z) :
    ∀ z, (f.comp φ.toRingHom) (algebraMap B T.CoordinateRing z) = i z := by
  intro z
  change f (φ (algebraMap B T.CoordinateRing z)) = _
  rw [φ.commutes,hf]

def TraceMorphismPoints : Prop :=
  ∀ (f : A →+* L) (hf : ∀ z, f (algebraMap B A z) = i z),
    q (traceRingPoint i Z E he (f.comp (algebraMap Z.CoordinateRing A))
      (trace_eval_source i Z f hf)) =
    traceRingPoint i T V hv (f.comp φ.toRingHom) (trace_eval_target i T φ f hf)

theorem trace_action_of_morphism
    (h : TraceMorphismPoints i Z T φ E V he hv q) :
    TraceChartAction i (algebraMap Z.CoordinateRing A ∘ traceRingCoords Z)
      (φ ∘ traceRingCoords T) E V q := by
  intro x hx f hf hs
  have coord := trace_ring_point_coords i Z E he (f.comp (algebraMap Z.CoordinateRing A))
    (trace_eval_source i Z f hf)
  have eq : traceRingPoint i Z E he (f.comp (algebraMap Z.CoordinateRing A))
      (trace_eval_source i Z f hf) = x :=
    affineCoords_inj E.toAffine (Point.some_ne_zero _) hx (coord.symm.trans hs)
  have act := h f hf
  rw [eq] at act
  rw [act]
  exact ⟨Point.some_ne_zero _,trace_ring_point_coords i T V hv (f.comp φ.toRingHom)
    (trace_eval_target i T φ f hf)⟩

end Q484.Crystal
