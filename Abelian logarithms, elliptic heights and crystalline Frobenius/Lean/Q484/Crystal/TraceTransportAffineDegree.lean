import Mathlib

namespace Q484.Crystal
open Polynomial
variable {S : Type*} [CommRing S]

private theorem trace_affine_euler (P : S[X]) (n : ℕ) :
    (X * derivative P).coeff n = P.coeff n * (n : S) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem trace_transport_affine_degree_coeff (P : S[X]) (a b c d e : S) :
    ((6*X^2+C a*X+C b)*P+(4*X^3+C c*X^2+C d*X+C e)*derivative P).coeff
      (P.natDegree+2) = (6+4*(P.natDegree : S))*P.leadingCoeff := by
  have h₁ : P.coeff (P.natDegree+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₂ : P.coeff (P.natDegree+2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₃ : P.coeff (P.natDegree+3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have x₁ (Q : S[X]) : (X*Q).coeff (P.natDegree+2) = Q.coeff (P.natDegree+1) :=
    coeff_X_mul Q (P.natDegree+1)
  have d₀ : (derivative P).coeff P.natDegree = 0 := by rw [coeff_derivative,h₁,zero_mul]
  have d₁ : (derivative P).coeff (P.natDegree+1) = 0 := by rw [coeff_derivative,h₂,zero_mul]
  have d₂ : (derivative P).coeff (P.natDegree+2) = 0 := by rw [coeff_derivative,h₃,zero_mul]
  rw [show (X : S[X])^3 = X^2*X by rw [pow_succ]]
  simp only [add_mul,mul_assoc,coeff_add,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_pow_mul,x₁,d₀,d₁,d₂,trace_affine_euler,h₁,h₂,leadingCoeff]
  ring

theorem trace_transport_affine_degree [Algebra ℚ S] (P : S[X]) (a b c d e u v : S)
    (h : (6*X^2+C a*X+C b)*P+(4*X^3+C c*X^2+C d*X+C e)*derivative P = C u+C v*X) :
    u = 0 ∧ v = 0 := by
  have l := trace_transport_affine_degree_coeff P a b c d e
  rw [h,coeff_add,coeff_mul_X _ (P.natDegree+1),coeff_C,coeff_C,ite_eq_right (by omega),
    ite_eq_right (by omega),add_zero] at l
  have hu : IsUnit (6+4*(P.natDegree : S)) := by
    have a : IsUnit (6+4*(P.natDegree : ℚ)) := isUnit_iff_ne_zero.mpr (by positivity)
    simpa only [map_add,map_mul,map_ofNat,map_natCast] using a.map (algebraMap ℚ S)
  have hp : P.leadingCoeff = 0 := hu.mul_right_eq_zero.mp l.symm
  have hz : P = 0 := leadingCoeff_eq_zero.mp hp
  rw [hz,map_zero,mul_zero,mul_zero,add_zero] at h
  constructor
  · simpa using congrArg (fun Q : S[X] => Q.coeff 0) h.symm
  · simpa using congrArg (fun Q : S[X] => Q.coeff 1) h.symm

end Q484.Crystal

