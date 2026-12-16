import Q484.Projection.ShiftIdentity
import Q484.Projection.ShiftGeometry
import Q484.Projection.ShiftUniversal
import Q484.Projection.ShiftParameter

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open scoped CategoryTheory.MonObj
namespace Q484.Projection
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
variable {I T K : Type} [Field K] [Fintype I] [Fintype T] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space I K) (i : I)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (k l : T → I)



theorem shiftCertificate [Nonempty T] [IsClosedImmersion e] [IsClosedImmersion j.left]
    (he : e ≫ projection I K = A.variety.hom) (cut : HyperplaneCut e i j.left) :
    ShiftCertificate (A := A) e i j k l := by
  obtain ⟨d⟩ := exists_shiftUniversal A e he (Sum.elim k l)
  obtain ⟨p⟩ := exists_shiftUniversal A e he l
  obtain ⟨G,hg⟩ := shiftGeometry (A := A) e k l d
  obtain ⟨m,H,hh⟩ := shiftParameter_of_universal A e j l p
  exact shiftIdentity (A := A) e i j k l cut hg (H := H) hh

end Q484.Projection
