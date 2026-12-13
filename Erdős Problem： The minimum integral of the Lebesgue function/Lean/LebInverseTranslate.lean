import LebBase
namespace Leb
set_option maxHeartbeats 1200000
variable {d a u x y s : ℝ}
private theorem ks (d a u : ℝ) : kernel d a u = kernel d u a := by
  unfold kernel
  congr 1 <;> ring

private theorem oneShift (hd : 0 < d) (ha : 0 ≤ a) (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hxa : |x-a| ≤ s) :
    |kernel d x u - kernel d a u| ≤
      s*(a+d)*(u+d)/(d*(a^2+d^2)*(u^2+d^2)) := by
  have hs := (abs_nonneg _).trans hxa
  have id : kernel d x u - kernel d a u =
      (x-a)*(u*d^2-u*a*x-d^2*(a+x))/(2*(x^2+d^2)*(a^2+d^2)*(u^2+d^2)) := by
    unfold kernel
    field_simp
    <;> ring
  have small : |u*d^2-u*a*x-d^2*(a+x)| ≤ (x+d)*(a+d)*(u+d) := by
    rw [abs_le]
    constructor <;> ring_nf <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  rw [id, abs_div, abs_of_pos (show 0 < 2*(x^2+d^2)*(a^2+d^2)*(u^2+d^2) by positivity),abs_mul]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul hxa small (abs_nonneg _) hs) (by positivity))
  have h : d*(x+d) ≤ 2*(x^2+d^2) := by nlinarith [sq_nonneg (x-d)]
  field_simp
  <;> nlinarith [mul_le_mul_of_nonneg_left h hs]

private theorem oneOrdered (hd : 0 < d) (hd2 : d ≤ 2) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : |x-a| ≤ s) (hyu : |y-u| ≤ s) (order : u ≤ a) :
    |kernel d x y - kernel d a u| ≤ 40*s/d^2*kernel d a u := by
  have hs := (abs_nonneg _).trans hxa
  have pos : 0 ≤ kernel d a u := by unfold kernel; positivity
  have bound : d*(a+d)*(u+d) ≤ 4*(a*u+d^2) := by
    nlinarith [mul_le_mul_of_nonneg_right hd2 (show 0 ≤ a*u by positivity),
      mul_le_mul_of_nonneg_right (show a+u+d ≤ 4 by linarith) (sq_nonneg d)]
  by_cases near : a+d ≤ 2*(x+d)
  · have comp : (a^2+d^2)*(x+d) ≤ 4*(x^2+d^2)*(a+d) := by
      calc
        _ ≤ (a+d)*(a+d)*(x+d) := by gcongr; nlinarith
        _ ≤ (a+d)*(2*(x+d))*(x+d) := by gcongr
        _ = 2*(x+d)^2*(a+d) := by ring
        _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith [sq_nonneg (x-d)]
    have p := oneShift hd ha hu hx hxa
    have q := oneShift hd hu hx hy hyu
    rw [ks d y x,ks d u x] at q
    have f : |kernel d x u - kernel d a u| ≤ 8*s/d^2*kernel d a u := by
      apply p.trans
      unfold kernel
      field_simp
      <;> nlinarith [mul_le_mul_of_nonneg_left bound hs]
    have g : |kernel d x y - kernel d x u| ≤ 32*s/d^2*kernel d a u := by
      apply q.trans
      unfold kernel
      have h := (mul_le_mul_of_nonneg_left comp (show 0 ≤ d*s*(u+d) by positivity)).trans
        (by
          have z := mul_le_mul_of_nonneg_left bound (show 0 ≤ 4*s*(x^2+d^2) by positivity)
          exact le_trans (le_of_eq (by ring)) z : d*s*(u+d)*(4*(x^2+d^2)*(a+d)) ≤
            4*s*(x^2+d^2)*(4*(a*u+d^2)))
      field_simp
      <;> nlinarith [h]
    refine (abs_sub_le _ (kernel d x u) _).trans ?_
    exact (add_le_add g f).trans (le_of_eq (by ring))
  · have sa : a ≤ 2*s := by linarith [(abs_le.mp hxa).1]
    have sd : d ≤ s := by linarith [(abs_le.mp hxa).1]
    have k : 1 ≤ 2*(a^2+d^2)*kernel d a u := by
      unfold kernel
      field_simp
      <;> nlinarith
    have j : kernel d x y ≤ 1/d^2 := by
      unfold kernel
      field_simp
      <;> nlinarith [sq_nonneg (x*d-y*d),sq_nonneg (x*y),sq_nonneg (x*d),sq_nonneg (y*d),sq_nonneg (d^2)]
    have b : 2*(a^2+d^2) ≤ 40*s := by nlinarith
    have l : 1/d^2 ≤ 40*s/d^2*kernel d a u := by
      field_simp
      <;> nlinarith [mul_le_mul_of_nonneg_right b pos]
    rw [abs_le]
    have m : 1 ≤ 40*s/d^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have n : 0 ≤ kernel d x y := by unfold kernel; positivity
    constructor <;> linarith [mul_le_mul_of_nonneg_right m pos]

theorem kernel_translate (hd : 0 < d) (hd2 : d ≤ 2) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : |x-a| ≤ s) (hyu : |y-u| ≤ s) :
    |kernel d x y - kernel d a u| ≤ 40*s/d^2*kernel d a u := by
  rcases le_total u a with h|h
  · exact oneOrdered hd hd2 ha ha1 hu hu1 hx hy hxa hyu h
  rw [ks d x y,ks d a u]
  exact oneOrdered hd hd2 hu hu1 ha ha1 hy hx hyu hxa h
#print axioms kernel_translate
end Leb
