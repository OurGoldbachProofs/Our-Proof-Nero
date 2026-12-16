import Mathlib.AlgebraicGeometry.AffineScheme

open AlgebraicGeometry
namespace Q484.Local

theorem allAffineCover (X : Scheme.{0}) : (⨆ i : X.affineOpens, (i.val : X.Opens)) = ⊤ :=
  iSup_affineOpens_eq_top X

end Q484.Local
