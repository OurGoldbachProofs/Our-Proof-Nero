import Q484.Crystal.TraceTransportBasisEta

namespace Q484.Crystal
open WeierstrassCurve
variable {S : Type*} [CommRing S]

def transportEtaCorrection (W : WeierstrassCurve.Affine S) (t z : S) : S :=
  -W.a₄*t-W.a₆*z -
  (1+W.a₁*t+W.a₃*z-W.a₂*t^2-W.a₄*t*z-W.a₆*z^2) *
    (W.a₃-W.a₂*W.a₁+W.a₂^2*t+W.a₂*W.a₄*z-2*W.a₄*t-3*W.a₆*z)
  -t^2*(-W.a₂*W.a₃+W.a₂*W.a₆*z)

/- Both terms are regular on their respective charts, even at 2. -/
set_option maxHeartbeats 2000000 in
theorem transport_eta_square (W : WeierstrassCurve.Affine S) (x y t z : S)
    (eq : W.Equation x y) (ht : t = x*z) (hz : y*z = 1) :
    (-(x^2*z)) * (-x - traceEtaCoeff W t z) =
      (y+W.a₁*x+W.a₃) + transportEtaCorrection W t z := by
  rw [WeierstrassCurve.Affine.equation_iff] at eq
  subst t
  have e : x^3*z = y+W.a₁*x+W.a₃-W.a₂*x^2*z-W.a₄*(x*z)-W.a₆*z := by
    linear_combination -z * eq + (y+W.a₁*x+W.a₃) * hz
  have d : x^3*z^2 =
      1+W.a₁*(x*z)+W.a₃*z-W.a₂*(x*z)^2-W.a₄*(x*z)*z-W.a₆*z^2 := by
    linear_combination z * e + hz
  unfold traceEtaCoeff transportEtaCorrection
  linear_combination e -
    (W.a₃-W.a₂*W.a₁+W.a₂^2*(x*z)+W.a₂*W.a₄*z-2*W.a₄*(x*z)-3*W.a₆*z) * d

end Q484.Crystal

