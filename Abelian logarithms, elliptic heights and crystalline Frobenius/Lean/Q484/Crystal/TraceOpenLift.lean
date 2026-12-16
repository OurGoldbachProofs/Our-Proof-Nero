import Q484.Crystal.TraceResidueCoords
import Q484.Crystal.TraceResidueFractions

namespace Q484.Crystal
open MvPolynomial

theorem trace_open_lift {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k) [IsLocalHom r]
    (E : WeierstrassCurve L) (U : WeierstrassCurve k)
    (red : E.toAffine.Point → U.toAffine.Point) (hr : TracePointResidue i r E U red)
    (surj : Function.Surjective red) (D : MvPolynomial Bool B)
    (t : U.toAffine.Point) (ht : t ≠ 0) (hd : eval (affineCoords U.toAffine t) (map r D) ≠ 0) :
    ∃ x : E.toAffine.Point, x ≠ 0 ∧ eval (affineCoords E.toAffine x) (map i D) ≠ 0 := by
  obtain ⟨x,rfl⟩ := surj t
  obtain ⟨S,si,sr⟩ := trace_residue_coords i r E U red hr x ht
  rw [← sr,eval_map,← eval₂_comp] at hd
  have hu : IsUnit (eval S D) := isUnit_of_map_unit r _ (isUnit_iff_ne_zero.mpr hd)
  refine ⟨x,fun e => ht ((congrArg red e).trans hr.origin),?_⟩
  rw [← si,eval_map,← eval₂_comp]
  exact (hu.map i).ne_zero

end Q484.Crystal

