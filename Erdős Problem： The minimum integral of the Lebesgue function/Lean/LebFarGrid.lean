import LebFarGridSinReady
import LebFarGridMass
import LebFarGridKernel
import LebFarGridError
import LebFarGridProduct
import LebFarGridQuadReal
import LebNearGridRatio
import LebFarErrorGrid
open Real Filter MeasureTheory
namespace Leb

set_option maxHeartbeats 800000 in
theorem grid_explicit (n : ℕ) (hn : 10 ≤ n) (θ : ℝ) :
    |smoothA (zeros n) θ - 2/π * smooth (r n) w θ| ≤ 100 / n ∧
    |smoothB (zeros n) θ - 1/π * smooth (r n) w θ| ≤ 100 / n := by
  have hn' : 0 < n := by omega
  obtain ⟨α,ia,k,c,hk,hp⟩ := grid_kernel hn θ
  obtain ⟨β,ib,l,d,hl,hw⟩ := grid_sin n (by omega)
  obtain ⟨f,hf,bd,err⟩ := grid_product hn θ k c l d hk hl hp hw
  obtain ⟨cf,q,z⟩ := grid_quad_real hn' (fun i : α × β => k i.1 + l i.2)
    (fun i => c i.1 * d i.2) bd f hf
  obtain ⟨cp,pos,sp,ip⟩ := grid_mass hn θ
  obtain ⟨b,a⟩ := grid_error hn' (fun s => (f s).re)
    (fun s => poisson (r n) (θ-s) * w s) (fun s => poisson (r n) (θ-s))
    cf (cp.mul Real.continuous_sin.abs) cp pos ip sp err q z
  have transfer (x y t : ℝ) (h : |x - t * y| ≤ 200 / n) :
      |1/(2*π) * x - t * (1/(2*π) * y)| ≤ 100 / n := by
    rw [mul_left_comm t, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ)<1/(2*π))]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have u : 1/(2*π) ≤ (1/2:ℝ) := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Real.pi_gt_three]
    exact (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (200:ℝ)/n)).trans (by apply le_of_eq; ring)
  constructor
  · have e : ∀ s, density (zeros n) s = w s * |Real.cos (n*s)| := by
      intro s
      have t : p (zeros n) s = Real.cos (n*s) := cheb_prod_cos hn' s
      rw [density, t, abs_mul]; rfl
    unfold smoothA smooth
    simp_rw [e, ← mul_assoc (poisson _ _) (w _) _]
    exact transfer _ _ _ a
  · unfold smoothB smooth
    simp_rw [atom, zeros_abs_deriv_grid hn', ← mul_div_assoc (poisson _ _) (w _) _]
    rw [← Finset.sum_div]
    exact transfer _ _ _ b

theorem grid : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |smoothA (zeros n) t - 2/π * smooth (r n) w t| ≤ C / n ∧
      |smoothB (zeros n) t - 1/π * smooth (r n) w t| ≤ C / n :=
  ⟨100, by norm_num, (eventually_ge_atTop 10).mono fun n hn => grid_explicit n hn⟩

theorem discrepancy_bounds :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, Continuous (discrepancy n) ∧
      (∀ t, discrepancy n t ≤ A * h n * Real.log n) ∧
      (∫ t in (-π)..π, discrepancy n t) ≤ A * h n :=
  discrepancy_of_grid grid
#print axioms grid
#print axioms discrepancy_bounds
end Leb
