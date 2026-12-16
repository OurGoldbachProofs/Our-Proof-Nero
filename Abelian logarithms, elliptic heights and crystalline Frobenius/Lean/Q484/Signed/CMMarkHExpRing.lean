import Mathlib

namespace Q484.Signed
open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def cmMarkHKernel (b : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | i+1 => -b i * algebraMap ℚ R (1 / ((i+1).factorial : ℚ))

noncomputable def cmMarkHSeries (b : ℕ → R) : PowerSeries R :=
  (PowerSeries.exp R).subst (cmMarkHKernel b)

noncomputable def cmMarkHDeriv (b : ℕ → R) (n : ℕ) : R :=
  (n.factorial : R) * coeff n (cmMarkHSeries b)

@[simp] theorem cmMarkHKernel_zero (b : ℕ → R) : constantCoeff (cmMarkHKernel b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, cmMarkHKernel, coeff_mk]

theorem cmMarkHSeries_derivative (b : ℕ → R) :
    derivative (cmMarkHSeries b) = derivative (cmMarkHKernel b) * cmMarkHSeries b := by
  unfold cmMarkHSeries
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (cmMarkHKernel_zero b)),
    derivative_exp, mul_comm]

@[simp] theorem cmMarkHDeriv_zero (b : ℕ → R) : cmMarkHDeriv b 0 = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' (cmMarkHKernel_zero b)
  have hz : constantCoeff (subst (cmMarkHKernel b) (PowerSeries.exp R - 1) : PowerSeries R) = 0 :=
    constantCoeff_subst_eq_zero (cmMarkHKernel_zero b) _ (by simp [constantCoeff_exp])
  rw [← coe_substAlgHom hs, map_sub, map_one, map_sub, map_one, sub_eq_zero,
    coe_substAlgHom hs] at hz
  simpa only [cmMarkHDeriv, cmMarkHSeries, coeff_zero_eq_constantCoeff, Nat.factorial_zero,
    Nat.cast_one, one_mul] using hz

private theorem cm_mark_ring_step (f : PowerSeries R) (n : ℕ) :
    (n.factorial : R) * coeff n (derivative f) =
      ((n+1).factorial : R) * coeff (n+1) f := by
  rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

theorem cmMarkHKernel_deriv (b : ℕ → R) (i : ℕ) :
    (i.factorial : R) * coeff i (derivative (cmMarkHKernel b)) = -b i := by
  have hf : ((i+1).factorial : R) * algebraMap ℚ R (1 / ((i+1).factorial : ℚ)) = 1 := by
    have he : ((i+1).factorial : ℚ) * (1 / ((i+1).factorial : ℚ)) = 1 := by
      rw [one_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    simpa only [map_mul, map_natCast, map_one] using congrArg (algebraMap ℚ R) he
  rw [cm_mark_ring_step, cmMarkHKernel, coeff_mk]
  change ((i+1).factorial : R) * (-b i * algebraMap ℚ R (1 / ((i+1).factorial : ℚ))) = _
  rw [mul_left_comm, hf, mul_one]

theorem cmMarkHDeriv_succ (b : ℕ → R) (n : ℕ) :
    cmMarkHDeriv b (n+1) = ∑ i ∈ Finset.range (n+1),
      (n.choose i : R) * (-b i * cmMarkHDeriv b (n-i)) := by
  unfold cmMarkHDeriv
  rw [← cm_mark_ring_step, cmMarkHSeries_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i (derivative (cmMarkHKernel b)) * coeff j (cmMarkHSeries b)), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : (n.choose i : R) * i.factorial * (n-i).factorial = n.factorial := by
    simpa only [Nat.cast_mul] using congrArg (fun m : ℕ => (m : R))
      (Nat.choose_mul_factorial_mul_factorial hin)
  rw [← cmMarkHKernel_deriv b i, ← he]
  ring

end Q484.Signed
