import LebChebNodePoly
open Real
noncomputable section
namespace Leb
variable {n : ℕ}

private theorem grid_cos_zero (hn : 0 < n) (j : Fin n × Bool) :
    Real.cos (n * phi (zeros n) j) = 0 := by
  rw [← cheb_prod_cos hn]
  have h : Real.cos (phi (zeros n) j) = zeros n j.1 := by
    unfold phi
    split <;> simp [Real.cos_arccos (Real.neg_one_le_cos (angle n j.1))
      (Real.cos_le_one (angle n j.1)),zeros]
  rw [Finset.prod_eq_zero (Finset.mem_univ j.1) (sub_eq_zero.mpr h),mul_zero]

private theorem grid_deriv (hn : 0 < n) (t : ℝ) :
    deriv (p (zeros n)) t = -Real.sin (n * t) * n := by
  have eq : p (zeros n) = fun x => Real.cos (n * x) := funext (cheb_prod_cos hn)
  rw [eq]
  simpa using (((hasDerivAt_id' t).const_mul (n : ℝ)).cos).deriv

theorem zeros_abs_deriv_grid (hn : 0 < n) (j : Fin n × Bool) :
    |deriv (p (zeros n)) (phi (zeros n) j)| = n := by
  have h := Real.sin_sq_add_cos_sq (n * phi (zeros n) j)
  rw [grid_cos_zero hn j,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  rw [grid_deriv hn,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      ← Real.sqrt_sq_eq_abs,h,Real.sqrt_one,one_mul]

theorem zeros_quotient_grid (hn : 0 < n) (j : Fin n × Bool) (t : ℝ) :
    quotient (zeros n) j t = Real.sin (n*t) / n := by
  have h : deriv (p (zeros n)) (phi (zeros n) j) ≠ 0 := by
    apply abs_pos.mp
    rw [zeros_abs_deriv_grid hn]
    positivity
  unfold quotient
  apply (div_eq_div_iff h (by positivity : (n:ℝ) ≠ 0)).mpr
  rw [grid_deriv hn, show p (zeros n) (phi (zeros n) j+t) =
    Real.cos (n * (phi (zeros n) j+t)) from cheb_prod_cos hn _,mul_add,Real.cos_add,
    grid_cos_zero hn]
  ring

end Leb
