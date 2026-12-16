import Q484.CrystalFull.TransportIteratedFactor

namespace Q484.Crystal
open Polynomial
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal S} (h : DividedPowers I) {z : S}
    (D : Derivation R S S)
set_option maxHeartbeats 3000000

def transportCoeffDeriv : Derivation R S[X] S[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

theorem transport_coeff_monomial (n : ℕ) (a : S) :
    transportCoeffDeriv D (monomial n a) = monomial n (D a) := by
  simp [transportCoeffDeriv]

theorem transport_iterated_deriv (hz : z ∈ I) (hc : compatiblePD R h z)
    (A B : S[X]) :
    D (transportIterated h z A B) =
      transportIterated h z (transportCoeffDeriv D A) B +
      transportIterated h z A (transportCoeffDeriv D B) +
      pdAtZero h z A * B.eval z * D z := by
  induction A using Polynomial.induction_on' with
  | add A C ha hc' =>
    simp only [map_add,LinearMap.add_apply,ha,hc']
    ring
  | monomial i a =>
    induction B using Polynomial.induction_on' with
    | add B C hb hc' =>
      simp only [map_add,eval_add,hb,hc']
      ring
    | monomial j b =>
      rw [transport_coeff_monomial,transport_coeff_monomial]
      simp only [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul, map_smul,
        LinearMap.smul_apply,eval_smul,smul_eq_mul]
      rw [Derivation.leibniz,Derivation.leibniz,transport_iterated_power_deriv h D hz hc]
      simp only [smul_eq_mul]
      ring

theorem transport_iterated_homotopy (hz : z ∈ I) (hc : compatiblePD R h z)
    (A B U V : S[X])
    (ha : transportCoeffDeriv D A = derivative U)
    (hb : transportCoeffDeriv D B = derivative V)
    (wedge : U*B = A*V) :
    D (transportIterated h z A B) =
      pdAtZero h z A * (V.eval z + B.eval z * D z) - pdAtZero h z B * U.eval 0 := by
  rw [transport_iterated_deriv h D hz hc,ha,hb,transport_iterated_left,wedge]
  linear_combination transport_iterated_right h z hz A V

end
end Q484.Crystal

