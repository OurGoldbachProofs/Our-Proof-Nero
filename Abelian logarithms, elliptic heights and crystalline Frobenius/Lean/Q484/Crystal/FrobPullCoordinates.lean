import Q484.Crystal.FrobPullback
import Q484.Crystal.TraceLaurentOrigin

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable {k : Type*} [Field k] (W : Affine k)

theorem curveFieldEquiv_X (e : k ≃+* k) :
    curveFieldEquiv W e (traceGenericX W) = traceGenericX (W.map e.toRingHom) := by
  rw [curveFieldEquiv, traceGenericX, traceGenericX,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  change CoordinateRing.map W e.toRingHom (CoordinateRing.mk W (C X)) =
    CoordinateRing.mk (W.map e.toRingHom) (C X)
  rw [CoordinateRing.map_mk, map_C]
  exact congrArg (fun q : k[X] => CoordinateRing.mk (W.map e.toRingHom) (C q))
    (Polynomial.map_X e.toRingHom)

theorem curveFieldEquiv_Y (e : k ≃+* k) :
    curveFieldEquiv W e (traceGenericY W) = traceGenericY (W.map e.toRingHom) := by
  rw [curveFieldEquiv, traceGenericY, traceGenericY,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  change CoordinateRing.map W e.toRingHom (CoordinateRing.mk W X) =
    CoordinateRing.mk (W.map e.toRingHom) X
  rw [CoordinateRing.map_mk, map_X]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP W.FunctionField p]

theorem relative_frob_pull_X :
    relativeFrobPull W p (traceGenericX (W.map (frobeniusEquiv k p).toRingHom)) =
      traceGenericX W ^ p := by
  rw [← curveFieldEquiv_X]
  exact congrArg (fun x : W.FunctionField => x ^ p)
    ((curveFieldEquiv W (frobeniusEquiv k p)).symm_apply_apply _)

theorem relative_frob_pull_Y :
    relativeFrobPull W p (traceGenericY (W.map (frobeniusEquiv k p).toRingHom)) =
      traceGenericY W ^ p := by
  rw [← curveFieldEquiv_Y]
  exact congrArg (fun x : W.FunctionField => x ^ p)
    ((curveFieldEquiv W (frobeniusEquiv k p)).symm_apply_apply _)

end Q484.Crystal
