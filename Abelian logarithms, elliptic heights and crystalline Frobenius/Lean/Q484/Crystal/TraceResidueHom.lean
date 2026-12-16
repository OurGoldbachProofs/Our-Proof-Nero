import Q484.Crystal.TraceResidueAdd
import Q484.Crystal.TraceResidueGeneral
import Q484.Crystal.TraceNoTwoTorsion
import Q484.Crystal.InfPoints

namespace Q484.Crystal
open WeierstrassCurve Filter

variable {B L k : Type*} [CommRing B] [Field L] [Field k] [DecidableEq L] [DecidableEq k]
    [IsAlgClosed k] [Infinite k]

def traceResidueHom (i : B →+* L) (r : B →+* k) [IsLocalHom r] (E : WeierstrassCurve B)
    [(E.map i).IsElliptic] [(E.map r).IsElliptic]
    (red : (E.map i).toAffine.Point → (E.map r).toAffine.Point)
    (hr : TracePointResidue i r (E.map i) (E.map r) red)
    (surj : Function.Surjective red)
    (inf : ∀ P Q, red P = 0 → red Q ≠ 0 → red (P+Q) = red Q) :
    (E.map i).toAffine.Point →+ (E.map r).toAffine.Point where
  toFun := red
  map_zero' := hr.origin
  map_add' := by
    haveI : Infinite (E.map r).toAffine.Point := infinite_affine_points _
    apply trace_residue_add_general red surj
    intro P
    filter_upwards [trace_no_two_torsion (E.map r).toAffine
      (affineCoords (E.map r).toAffine (red P) false)] with t ht
    intro Q hQ
    subst t
    by_cases hp : red P = 0
    · rw [inf P Q hp ht.1,hp,zero_add]
    exact trace_residue_add_of_ne i r E red hr P Q hp ht.1 ht.2.1.symm

end Q484.Crystal
