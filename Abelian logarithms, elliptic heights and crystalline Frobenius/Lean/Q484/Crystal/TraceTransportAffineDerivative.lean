import Mathlib

namespace Q484.Crystal
open Polynomial

theorem trace_transport_affine_derivative {S U : Type*} [CommRing S] [CommRing U]
    [Algebra S U] (δ : Derivation S U U) (x Y : U) (a b c : S)
    (hx : δ x = Y)
    (hy : δ Y = 6*x^2 + algebraMap S U a*x + algebraMap S U b)
    (he : Y^2 = 4*x^3 + algebraMap S U a*x^2 + 2*algebraMap S U b*x + algebraMap S U c)
    (P Q : S[X]) :
    δ (aeval x P + Y * aeval x Q) =
      aeval x ((6*X^2 + C a*X + C b)*Q +
        (4*X^3 + C a*X^2 + 2*C b*X + C c)*derivative Q) +
      Y * aeval x (derivative P) := by
  rw [map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval, hx, hy]
  simp only [smul_eq_mul, map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C]
  rw [← he]
  ring

end Q484.Crystal
