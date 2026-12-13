import LebReflectAlgebra
import LebReflectNodal
import LebReflectShift
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb
variable {n : ℕ} {d : ℝ} {x : Fin n → ℝ}
def oneNear (d : ℝ) (x : Fin n → ℝ) (j : Fin n × Bool) (t : ℝ) :=
  g d (a (t-phi x j)) / a (t-phi x j) * |a (t+phi x j)-a (t-phi x j)| *
    (|p x t| / |deriv (p x) (phi x j)|)
theorem oneNear_meas (j : Fin n × Bool) : Measurable (oneNear d x j) := by
  unfold oneNear a w g p nodal
  fun_prop
theorem oneNear_periodic (j : Fin n × Bool) : Function.Periodic (oneNear d x j) (2*π) := by
  have per : Function.Periodic a (2*π) := by
    intro t
    unfold a w
    rw [show (t+2*π)/2=t/2+π by ring,Real.sin_add_pi,abs_neg]
  intro t
  unfold oneNear p
  rw [show t+2*π-phi x j=t-phi x j+2*π by ring,show t+2*π+phi x j=t+phi x j+2*π by ring,
    per _,per _,cos_periodic _]
theorem oneNear_eq (hd : 0 < d) (hx : Interior x) (j : Fin n × Bool) (t : ℝ) :
    2 * (atom x j * (density x t * (1 / |cos t - cos (phi x j)|) -
      density x t * K d t (phi x j))) = oneNear d x j t + oneNear d x j (-t) := by
  have neg (t : ℝ) : a (-t) = a t := by simp [a,w,neg_div]
  have even : p x (-t) = p x t := by simp [p]
  unfold oneNear
  rw [show -t-phi x j = -(t+phi x j) by ring,show -t+phi x j = -(t-phi x j) by ring,
    neg,neg,even,abs_sub_comm (a (t-phi x j)) (a (t+phi x j))]
  unfold density
  by_cases e : cos t = cos (phi x j)
  · have z : p x t = 0 := by rw [p,e]; exact p_phi hx j
    simp [z]
  have pos := abs_pos.mpr (sub_ne_zero.mpr e)
  rw [a_cos] at pos ⊢
  have hy : 0 < a (t-phi x j) := lt_of_le_of_ne (abs_nonneg _) (by
    intro h; rw [← h] at pos; simp at pos)
  have hz : 0 < a (t+phi x j) := lt_of_le_of_ne (abs_nonneg _) (by
    intro h; rw [← h] at pos; simp at pos)
  have id := split_scalar hd hy hz
  rw [← a_sin] at id
  unfold atom w K
  rw [abs_mul]
  convert congrArg (fun u : ℝ => u * (|p x t| / |deriv (p x) (phi x j)|)) id using 1 <;> ring
theorem density_K_int (hd : 0 < d) (s : ℝ) :
    IntervalIntegrable (fun t => density x t * K d t s) volume (-π) π := by
  have aux {u : ℝ} (hu : 0 < u) : Continuous (fun t => kernel u (a (t-s)) (a (t+s))) := by
    have num : Continuous (fun t => a (t-s) * a (t+s) + u^2) := by unfold a w; fun_prop
    have den : Continuous (fun t => 2 * (a (t-s)^2+u^2) * (a (t+s)^2+u^2)) := by unfold a w; fun_prop
    exact num.div den (fun t => by positivity)
  have den : Continuous (density x) := by unfold density p nodal; fun_prop
  exact (den.mul ((((continuous_const (y := (4 : ℝ))).mul (aux hd)).sub (aux (by positivity : 0 < 2*d))).div_const 3)).intervalIntegrable _ _
end Leb
