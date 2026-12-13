import LebInverseBase
import LebInverseKernel
open Real
noncomputable section
namespace Leb

theorem inverse_K_symm (d x y : ℝ) : K d x y = K d y x := by
  have e : a (x-y) = a (y-x) := by
    rw [← neg_sub x y]
    simp only [a,w,neg_div,Real.sin_neg,abs_neg]
  unfold K
  rw [e,add_comm x y]

theorem step_error_aux {p q z r k ε : ℝ}
    (hp : |p-k| ≤ ε*k) (hq : |q-k| ≤ ε*k)
    (hz : |z-r| ≤ ε*r) (hr : |r-k| ≤ k/100)
    (he : 0 ≤ ε) : |p+q-z-k| ≤ (4*ε+1/100)*k := by
  have hk : 0 ≤ k := by linarith [abs_nonneg (r-k)]
  have le := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 he
  rw [abs_le] at hp hq hz hr ⊢
  constructor <;> nlinarith [mul_nonneg he hk]

theorem shiftPlus {d : ℝ} (hd : 0 < d) (x : ℝ) :
    |((x:ℂ)+d*Complex.I).im| ≤ d := by simp [abs_of_pos hd]
theorem shiftMinus {d : ℝ} (hd : 0 < d) (x : ℝ) :
    |((x:ℂ)-d*Complex.I).im| ≤ d := by simp [abs_of_pos hd]

end Leb
