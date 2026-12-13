import Mathlib
open Complex Finset
namespace Leb

private theorem geom_error (z : ℂ) (hz : ‖z‖ < 1) (D : ℕ) :
    ‖(∑ j ∈ range (D+1), z^j) - 1/(1-z)‖ ≤ ‖z‖^(D+1)/(1-‖z‖) := by
  have lb : 1 - ‖z‖ ≤ ‖1-z‖ := by simpa using norm_sub_norm_le (1:ℂ) z
  have ne : 1-z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hz) lb)
  rw [← mul_div_cancel_right₀ (∑ j ∈ range (D+1), z^j) ne, ← sub_div,
    geom_sum_mul_neg, sub_right_comm, sub_self, zero_sub, norm_div, norm_neg, norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hz) lb

private theorem split_kernel (r : ℝ) (D : ℕ) (t : ℂ) :
    (∑ k ∈ Icc (-(D : ℤ)) D, (r:ℂ)^k.natAbs * exp (I * k * t)) =
      (∑ j ∈ range (D+1), ((r:ℂ)*exp (t*I))^j) +
      (∑ j ∈ range (D+1), ((r:ℂ)*exp (-t*I))^j) - 1 := by
  induction D with
  | zero => simp
  | succ d ih =>
    have eq : Icc (-(↑(d+1 : ℕ) : ℤ)) ↑(d+1 : ℕ) =
        insert (-(↑(d+1 : ℕ) : ℤ)) (insert ↑(d+1 : ℕ) (Icc (-(d:ℤ)) d)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [eq, sum_insert (by simp only [mem_insert,mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih,
      sum_range_succ _ (d+1), sum_range_succ (fun j => ((r:ℂ)*exp (-t*I))^j) (d+1)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
      mul_pow, ← exp_nat_mul]
    ring_nf

theorem poisson_trunc_error (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (D : ℕ) (s θ : ℝ) :
    ‖(∑ k ∈ Finset.Icc (-(D : ℤ)) D, (r:ℂ)^k.natAbs * Complex.exp (Complex.I * k * ((s:ℂ)-θ))) -
      (((1-r^2)/(1-2*r*Real.cos (θ-s)+r^2) : ℝ) : ℂ)‖ ≤ 2*r^(D+1)/(1-r) := by
  let z := (r:ℂ)*exp (((s:ℂ)-θ)*I)
  let w := (r:ℂ)*exp (-((s:ℂ)-θ)*I)
  have nz : ‖z‖ = r := by
    unfold z; rw [← ofReal_sub,norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have nw : ‖w‖ = r := by
    unfold w; rw [← ofReal_sub,← ofReal_neg,norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have ne : 1-z ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h,norm_one] at nz; linarith)
  have me : 1-w ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h,norm_one] at nw; linarith)
  have zw : z*w = (r:ℂ)^2 := by
    unfold z w
    rw [mul_mul_mul_comm, ← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one,sq]
  have hs : z+w = 2*(r:ℂ)*(Real.cos (θ-s):ℂ) := by
    rw [← Real.cos_neg, neg_sub, ofReal_cos, ofReal_sub, Complex.cos]
    unfold z w; ring
  have hk : (((1-r^2)/(1-2*r*Real.cos (θ-s)+r^2) : ℝ) : ℂ) = 1/(1-z)+1/(1-w)-1 := by
    push_cast at hs ⊢
    rw [← hs,← zw,show 1-(z+w)+z*w = (1-z)*(1-w) by ring]
    field_simp
    ring
  have a := geom_error z (by rwa [nz]) D
  have b := geom_error w (by rwa [nw]) D
  rw [nz] at a
  rw [nw] at b
  rw [split_kernel,hk,sub_sub_sub_cancel_right,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add a b).trans (by right; ring))

#print axioms poisson_trunc_error
end Leb
