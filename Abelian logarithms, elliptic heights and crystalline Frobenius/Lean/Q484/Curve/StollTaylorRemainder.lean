import Q484.Curve.AnalyticStack

namespace Q484.Curve
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]

private theorem stollFiniteDerivative (a : ℕ → K) (n : ℕ) (z : K) :
    HasDerivAt (fun x => ∑ i ∈ Finset.range (n+1), a i * x^i)
      (∑ i ∈ Finset.range n, a (i+1) * ((i+1 : ℕ) : K) * z^i) z := by
  induction n with
  | zero => simpa using hasDerivAt_const z (a 0)
  | succ n ih =>
    have h : HasDerivAt (fun x => a (n+1) * x^(n+1))
        (a (n+1) * ((n+1 : ℕ) : K) * z^n) z := by
      simpa only [Nat.add_sub_cancel, mul_one, mul_assoc, Pi.pow_apply] using!
        ((hasDerivAt_id' z).pow (n+1)).const_mul (a (n+1))
    simp only [Finset.sum_range_succ] at ih ⊢
    exact ih.add h

set_option maxHeartbeats 800000 in
theorem stollTaylorRemainder (f r : K → K) (a : ℕ → K) (n : ℕ)
    (hf : AnalyticAt K f 0) (hr : AnalyticAt K r 0)
    (he : f =ᶠ[𝓝 0] fun z => (∑ i ∈ Finset.range (n+1), a i * z^i) + z^(n+1)*r z) :
    localIntegralTaylor f n = a n := by
  induction n generalizing f r a with
  | zero =>
    rw [localIntegralTaylor_zero,he.self_of_nhds]
    simp
  | succ n ih =>
    let b := fun i : ℕ => a (i+1) * ((i+1 : ℕ) : K)
    let s := fun z => ((n+2 : ℕ) : K) * r z + z * deriv r z
    have hs : AnalyticAt K s 0 :=
      (analyticAt_const.mul hr).add (analyticAt_id.mul hr.deriv)
    have hd : deriv f =ᶠ[𝓝 0] fun z =>
        (∑ i ∈ Finset.range (n+1), b i * z^i) + z^(n+1)*s z := by
      filter_upwards [he.eventually_nhds,hr.eventually_analyticAt] with z hz hzr
      have hp : HasDerivAt (fun x : K => x^(n+2)) (((n+2 : ℕ) : K) * z^(n+1)) z := by
        have hpow := (hasDerivAt_id' z).pow (n+1+1)
        rw [show ((fun x : K => x) ^ (n+1+1)) = fun x => x^(n+2) by
          funext x; simp only [Pi.pow_apply]] at hpow
        simpa only [Nat.add_sub_cancel, mul_one] using! hpow
      have h := (stollFiniteDerivative a (n+1) z).add (hp.mul hzr.differentiableAt.hasDerivAt)
      refine (h.congr_of_eventuallyEq hz).deriv.trans ?_
      unfold b s
      rw [pow_succ z (n+1)]
      ring
    have hi := ih (deriv f) s b hf.deriv hs hd
    unfold localIntegralTaylor at hi ⊢
    unfold b at hi
    rw [smul_eq_mul] at hi
    have hn : ((n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
      smul_eq_mul, mul_right_comm, hi, mul_assoc, mul_inv_cancel₀ hn, mul_one]

end Q484.Curve
