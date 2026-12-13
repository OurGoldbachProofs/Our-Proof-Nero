import LebBase
import LebRecipFirstKernel
open Finset
namespace Leb
private theorem grid_geom {x : ℝ} (hx : 0 < x) (hl : x < 1) (m : ℕ) :
    1 - x^m ≤ m * (1-x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ hx.le hl.le (n := m)) (sub_pos.mpr hl).le]

set_option maxHeartbeats 500000 in
theorem grid_kernel {n : ℕ} (hn : 10 ≤ n) (θ : ℝ) :
    ∃ α : Type, ∃ _ : Fintype α, ∃ k : α → ℤ, ∃ c : α → ℂ,
    (∀ i, |k i| < (n:ℤ)) ∧ ∀ s : ℝ,
    ‖(∑ i, c i * Complex.exp ((k i:ℂ)*s*Complex.I)) - (poisson (r n) (θ-s):ℂ)‖ ≤ 1/(n:ℝ) := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl : (1:ℝ) < n := by linarith
  have hr : 0 < r n := Real.exp_pos _
  have lt : r n < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (div_pos (mul_pos (by norm_num) (Real.log_pos hl)) hp))
  have eq : r n ^ n = 1/(n:ℝ)^10 := by
    unfold r h
    rw [← Real.exp_nat_mul, show (n:ℝ)* -(10*Real.log n/n) = -((10:ℕ):ℝ) * Real.log n by
      norm_num; field_simp, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, one_div]
  have big : 2*(n:ℝ)^2+1 ≤ (n:ℝ)^10 := by
    apply le_trans _ (pow_le_pow_right₀ hl.le (show 3 ≤ 10 by decide))
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ)), one_le_pow₀ hl.le (n := 2)]
  have small : 2*(n:ℝ)^2 * r n ^ n ≤ 1-r n ^ n := by
    rw [eq]
    field_simp
    linarith
  have err : 2*r n^n/(1-r n) ≤ 1/(n:ℝ) := by
    rw [div_le_div_iff₀ (sub_pos.mpr lt) hp]
    apply le_of_mul_le_mul_left _ hp
    linarith only [small.trans (grid_geom hr lt n)]
  let S := Finset.Icc (-((n-1:ℕ):ℤ)) ((n-1:ℕ):ℤ)
  refine ⟨↥S,inferInstance,Subtype.val,fun i => (r n:ℂ)^i.val.natAbs *
    Complex.exp (-Complex.I * (i.val:ℂ) * θ),?_,?_⟩
  · intro i
    have hi := Finset.mem_Icc.mp i.property
    rw [abs_lt]
    omega
  · intro s
    have h := poisson_trunc_error (r n) hr lt (n-1) s θ
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    rw [← S.sum_attach (fun k : ℤ => (r n:ℂ)^k.natAbs *
      Complex.exp (Complex.I * k * ((s:ℂ)-θ)))] at h
    convert h.trans err using 3
    case e'_3.e'_6 => rfl
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
#print axioms grid_kernel
end Leb


