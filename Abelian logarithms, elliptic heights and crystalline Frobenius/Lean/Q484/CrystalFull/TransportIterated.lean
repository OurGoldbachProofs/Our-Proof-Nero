import Q484.Crystal.PDNonlinear

namespace Q484.Crystal
open Polynomial
noncomputable section
variable {S : Type*} [CommRing S] {I : Ideal S} (h : DividedPowers I) (z : S)

def transportIterated : S[X] →ₗ[S] S[X] →ₗ[S] S :=
  Polynomial.lsum fun n => LinearMap.toSpanSingleton S _ (pdWeighted h z n)

theorem transport_iterated_pow (i : ℕ) :
    transportIterated h z (X^i) = pdWeighted h z i := by
  rw [show (X^i : S[X]) = monomial i 1 by simp [← C_mul_X_pow_eq_monomial]]
  simp [transportIterated]

theorem transport_iterated_left (A B : S[X]) :
    transportIterated h z (derivative A) B =
      pdAtZero h z (A * B) - A.eval 0 * pdAtZero h z B := by
  induction A using Polynomial.induction_on' with
  | add A C ha hc =>
    rw [map_add,map_add,LinearMap.add_apply,ha,hc,add_mul,map_add,eval_add]
    ring
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,map_smul,LinearMap.smul_apply,
      smul_mul_assoc,map_smul,eval_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    cases i with
    | zero => simp
    | succ i =>
      rw [derivative_X_pow,Nat.succ_sub_one,← smul_eq_C_mul,map_smul,LinearMap.smul_apply,
        transport_iterated_pow,smul_eq_mul,Nat.cast_succ,pdWeighted_mul,eval_pow,eval_X,
        zero_pow (Nat.succ_ne_zero i)]
      ring

theorem transport_iterated_right (hz : z ∈ I) (A B : S[X]) :
    pdAtZero h z (A * B) + transportIterated h z A (derivative B) =
      pdAtZero h z A * B.eval z := by
  induction A using Polynomial.induction_on' with
  | add A C ha hc =>
    rw [add_mul,map_add,map_add,LinearMap.add_apply,map_add]
    linear_combination ha + hc
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,smul_mul_assoc,map_smul,map_smul,
      LinearMap.smul_apply,map_smul,transport_iterated_pow,pdAtZero_pow]
    simp only [smul_eq_mul]
    linear_combination a * pdWeighted_derivative h hz i B

end
end Q484.Crystal
