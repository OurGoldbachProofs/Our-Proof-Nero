import Q484.Crystal.PDOverlapForms

namespace Q484.Crystal
open KaehlerDifferential
variable {R S : Type*} [CommRing R] [CommRing S]

def traceEtaCoeff (W : WeierstrassCurve.Affine S) (t z : S) : S :=
  -W.a₃*t + W.a₂*(1+W.a₁*t+W.a₃*z-W.a₂*t^2-W.a₄*t*z-W.a₆*z^2) +
    2*W.a₄*t^2 + 3*W.a₆*t*z

set_option maxHeartbeats 1000000 in
theorem trace_transport_eta_coeff (W : WeierstrassCurve.Affine S) (x y z : S)
    (eq : W.Equation x y) (hz : y*z = 1) :
    -x - traceEtaCoeff W (x*z) z =
      x^2*z^2*(3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) - 2*x*z*(2*y+W.a₁*x+W.a₃) := by
  rw [WeierstrassCurve.Affine.equation_iff] at eq
  have h : x^3*z^2 =
      1+W.a₁*(x*z)+W.a₃*z-W.a₂*(x*z)^2-W.a₄*(x*z)*z-W.a₆*z^2 := by
    linear_combination -z^2 * eq + (y*z+1+W.a₁*x*z+W.a₃*z) * hz
  unfold traceEtaCoeff
  linear_combination (W.a₂-3*x) * h + (4*x+W.a₁*x^2*z) * hz

set_option maxHeartbeats 1200000 in
theorem trace_transport_basis_eta [Algebra R S] (W : WeierstrassCurve.Affine S)
    (x y t z : S) (ω : KaehlerDifferential R S) (eq : W.Equation x y)
    (ht : t = x*z) (hz : y*z = 1)
    (dx : D R S x = (2*y+W.a₁*x+W.a₃) • ω)
    (dy : D R S y = (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) • ω) :
    (-x) • ω - traceEtaCoeff W t z • ω = D R S (-(x^2*z)) := by
  have dz : D R S z = -(z^2 • D R S y) := by
    have h := congrArg (D R S) hz
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
    have e := congrArg (fun w : KaehlerDifferential R S => z • w) h
    change z • (y • D R S z + z • D R S y) = z • (0 : KaehlerDifferential R S) at e
    rw [smul_add,smul_smul,smul_smul,mul_comm z y,hz,one_smul,smul_zero,← sq] at e
    exact eq_neg_of_add_eq_zero_left e
  rw [ht, ← sub_smul, trace_transport_eta_coeff W x y z eq hz,
    map_neg, Derivation.leibniz, sq x, Derivation.leibniz, dz, dx, dy]
  module

end Q484.Crystal
