import Q484.Curve.AnalyticStack

namespace Q484.Curve
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] {n : ℕ}

theorem stollIteratedDerivCoordinate (g : K → Fin n → K) (hg : AnalyticAt K g 0)
    (i : ℕ) (j : Fin n) :
    iteratedDeriv i g 0 j = iteratedDeriv i (fun t => g t j) 0 := by
  induction i generalizing g with
  | zero => simp
  | succ i ih =>
    have h : (fun t => deriv g t j) =ᶠ[𝓝 0] deriv (fun t => g t j) := by
      filter_upwards [hg.eventually_analyticAt] with t ht
      exact (hasDerivAt_pi.mp ht.differentiableAt.hasDerivAt j).deriv.symm
    rw [iteratedDeriv_succ',iteratedDeriv_succ',ih (deriv g) hg.deriv,h.iteratedDeriv_eq i]

theorem stollTaylorDerivative (g : K → Fin n → K) (hg : AnalyticAt K g 0)
    (i : ℕ) (j : Fin n) :
    differentialCoeffs (localIntegralTaylor g) i j =
      localIntegralTaylor (fun t => deriv g t j) i := by
  unfold differentialCoeffs localIntegralTaylor
  have hn : ((i + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [← Nat.cast_smul_eq_nsmul K,smul_smul,Nat.factorial_succ,Nat.cast_mul,
    mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hn,mul_one,
    Pi.smul_apply,iteratedDeriv_succ',stollIteratedDerivCoordinate (deriv g) hg.deriv i j]

end Q484.Curve
