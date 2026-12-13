import LebReflectPoint
import LebReflectAngular
import LebReflectMassB
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ} {d : ℝ}
theorem reflected_one (hn : 2 ≤ n) (hx : Interior x) (hd : 0 < d) (j : Fin n × Bool) :
    IntervalIntegrable (fun t => oneNear d x j (phi x j + t)) volume (-π) π ∧
    (∫ t in (-π)..π, oneNear d x j (phi x j + t)) =
      atom x j * (∫ t in (-π)..π, density x t * (1 / |cos t - cos (phi x j)|)) -
      atom x j * (∫ t in (-π)..π, density x t * K d t (phi x j)) := by
  have ht := paired_int hn hx j
  have hk := density_K_int (x:=x) hd (phi x j)
  have e := reflected_integrals (oneNear_meas (x:=x) (d:=d) j)
    (oneNear_periodic j) (fun t => by unfold oneNear g a w; positivity)
    ((ht.sub hk).const_mul (atom x j)) (oneNear_eq hd hx j) (phi x j)
  refine ⟨e.1,e.2.trans ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ht hk, mul_sub]

theorem near_as_sum (d : ℝ) (x : Fin n → ℝ) :
    (fun t => g d (a t) / a t * reflected x t) =
    (fun t => ∑ j, oneNear d x j (phi x j + t)) := by
  ext t
  unfold reflected
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold oneNear quotient
  rw [show phi x j + t - phi x j = t by ring,
    show a (phi x j + t + phi x j) = w (phi x j + t/2) by
      unfold a; congr 1; ring, abs_div,mul_assoc]

theorem near_integrable (hn : 2 ≤ n) (hx : Interior x) (hd : 0 < d) :
    IntervalIntegrable (fun t => g d (a t) / a t * reflected x t) volume (-π) π := by
  rw [near_as_sum]
  rw [← show (∑ j, fun t => oneNear d x j (phi x j + t)) = (fun t => ∑ j, oneNear d x j (phi x j+t)) by ext t; simp]
  exact IntervalIntegrable.sum Finset.univ (fun j _ => (reflected_one hn hx hd j).1)

theorem split (hn : 2 ≤ n) (hx : Interior x) (hd : 0 < d) :
    integral x = near d x + far d x := by
  rw [integral_paired hn hx]
  unfold near far paired
  rw [near_as_sum,intervalIntegral.integral_finsetSum (fun j _ => (reflected_one hn hx hd j).1)]
  simp_rw [fun j => (reflected_one hn hx hd j).2]
  rw [Finset.sum_sub_distrib]
  ring
#print axioms split
#print axioms near_integrable
end Leb
