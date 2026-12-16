import Q484.HeightGrid.HExp
import Q484.HeightGrid.HJet

namespace Q484.Signed
open PowerSeries Q484.HeightGrid

variable {K : Type*} [NormedField K] [CharZero K]

private theorem cm_mark_deriv_step (f : PowerSeries K) (n : ℕ) :
    (n.factorial : K) * coeff n (derivative f) =
      ((n+1).factorial : K) * coeff (n+1) f := by
  rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

theorem cm_mark_kernel_deriv (x : ℕ → K) (b : K) (r : ℕ → K)
    (hr0 : r 0 = -b) (hr : ∀ i, r (i+1) = -x i) (i : ℕ) :
    r i = (i.factorial : K) * coeff i (derivative (hJetKernel x b)) := by
  rw [cm_mark_deriv_step, hJetKernel, coeff_mk]
  cases i with
  | zero => simp [hr0]
  | succ i =>
    rw [hr]
    change -x i = ((i+2).factorial : K) * (-(x i / ((i+2).factorial : K)))
    rw [mul_neg, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

theorem cm_mark_hexp_coeff (x : ℕ → K) (b : K) (r u : ℕ → K)
    (hr0 : r 0 = -b) (hr : ∀ i, r (i+1) = -x i)
    (hu0 : u 0 = 1)
    (hu : ∀ n, u (n+1) = ∑ i ∈ Finset.range (n+1), (n.choose i : K) * (r i * u (n-i)))
    (n : ℕ) :
    u n = (n.factorial : K) * coeff n (hExpSeries (hJetKernel x b)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [hu0, coeff_zero_eq_constantCoeff, hExpSeries_constant (hJetKernel_zero x b)]
      simp
    | succ n =>
      rw [hu, ← cm_mark_deriv_step, hExpSeries_derivative (hJetKernel_zero x b),
        mul_comm (hExpSeries _), coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          coeff i (derivative (hJetKernel x b)) * coeff j (hExpSeries (hJetKernel x b))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have he : (n.choose i : K) * i.factorial * (n-i).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
      rw [cm_mark_kernel_deriv x b r hr0 hr, ih (n-i) (by omega), ← he]
      ring

end Q484.Signed

