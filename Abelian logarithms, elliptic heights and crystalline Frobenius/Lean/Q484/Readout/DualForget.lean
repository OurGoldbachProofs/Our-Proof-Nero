import Q484.TangentBase.Group
import Q484.Local.DualTranslate

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Readout
open Q484.Geometry Q484.Local

variable {K L : Type} [Field K] [Field L] [Algebra K L]

set_option maxHeartbeats 500000
theorem dualForget_mul {B : Over (Spec (.of K))} [GrpObj B]
    (y z : dualFieldSource L ⟶ ambientBase B L) :
    let e := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv (dualFieldSource L) B
    e.symm (y * z) = e.symm y * e.symm z := by
  let e := (Over.mapPullbackAdj (fieldSpecMap K L)).homEquiv (dualFieldSource L) B
  have hm (a b : (Over.map (fieldSpecMap K L)).obj (dualFieldSource L) ⟶ B) :
      e (a * b) = e a * e b := by
    simp only [e, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
  change e.symm (y * z) = e.symm y * e.symm z
  apply e.injective
  rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Q484.Readout

