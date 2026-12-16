import Q484.Mixed.SchemeTorus
import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Mixed
set_option backward.isDefEq.respectTransparency false

noncomputable def curveUniversalUnits (K : Type) [Field K] : Bool → (torusRing K Bool)ˣ :=
  torusCoordinates (AlgHom.id K (torusRing K Bool))

theorem curve_torus_multiplication (K : Type) [Field K] [GrpObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ) :
    schemeTorusPoints K F Unit (fun _ => x*y) =
      schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y) := by
  let z : Bool → Fˣ := fun b => if b then x else y
  let f := torusPoint (K := K) z
  have hz (b : Bool) : Units.map f.toMonoidHom (curveUniversalUnits K b) = z b := by
    apply Units.ext
    exact torusPoint_var (K := K) z (b,true)
  have h := congrArg (fun p => algebraSpecPoint K (torusRing K Bool) F f ≫ p) comult

  rw [MonObj.comp_mul,schemeTorusPoints_natural,schemeTorusPoints_natural,
    schemeTorusPoints_natural] at h
  simp only [map_mul,hz] at h
  exact h

end Q484.JointCrystal
