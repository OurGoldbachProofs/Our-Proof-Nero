import LebInverseTranslate
import LebInverseKernel
namespace Leb
theorem K_translate {δ a u x y s : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : |x-a| ≤ s) (hyu : |y-u| ≤ s) :
    |Kraw δ x y - Kraw δ a u| ≤ 80 * s / δ^2 * Kraw δ a u := by
  have hs := (abs_nonneg _).trans hxa
  have p : |Kd δ x y - Kd δ a u| ≤ 40*s/δ^2*Kraw δ a u :=
    (kernel_translate hd (by linarith) ha ha1 hu hu1 hx hy hxa hyu).trans
      (mul_le_mul_of_nonneg_left (Kd_le_K hd ha hu) (by positivity))
  have q : |Kd (2*δ) x y - Kd (2*δ) a u| ≤ 40*s/δ^2*Kraw δ a u := by
    apply (kernel_translate (show 0 < 2*δ by positivity) (by linarith) ha ha1 hu hu1 hx hy hxa hyu).trans
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
      ((Kd_double_le hd ha hu).trans (Kd_le_K hd ha hu)) (Kd_pos (by positivity) ha hu).le (by positivity)
  have h : 80*s/δ^2*Kraw δ a u = 2*(40*s/δ^2*Kraw δ a u) := by ring
  rw [h]
  unfold Kraw at *
  rw [abs_le] at p q ⊢
  constructor <;> linarith
#print axioms K_translate
end Leb
