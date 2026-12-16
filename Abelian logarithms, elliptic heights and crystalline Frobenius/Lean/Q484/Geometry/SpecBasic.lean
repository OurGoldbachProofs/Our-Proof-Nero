import Mathlib

namespace Q484.Geometry
open AlgebraicGeometry

theorem specBasic (R : CommRingCat.{0}) (a : R) :
    (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv a) = PrimeSpectrum.basicOpen a :=
  basicOpen_eq_of_affine a

end Q484.Geometry
