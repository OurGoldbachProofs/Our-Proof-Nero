import LebAttain
open Real Filter Topology
namespace Leb
variable {n : ℕ}

theorem lower_bound_closed {v : ℝ}
    (bound : ∀ x : Fin n → ℝ, Interior x → v ≤ integral x)
    {x : Fin n → ℝ} (hx : Good x) : v ≤ integral x := by
  have lim : Tendsto (fun t : ℝ => fun j => t * x j) (𝓝[<] 1) (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Iio 1) (continuousAt_id.mul_const (x j)) :
      Tendsto (fun t : ℝ => t * x j) (𝓝[<] 1) (𝓝 (1 * x j)))
  apply ge_of_tendsto ((continuousAt_integral hx.1).tendsto.comp lim)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hp
  change t < 1 at ht
  change 0 < t at hp
  apply bound
  refine ⟨fun i j eq => hx.1 (mul_left_cancel₀ hp.ne' eq),fun j => ?_⟩
  have low := mul_le_mul_of_nonneg_left (hx.2 j).1 hp.le
  have high := mul_le_mul_of_nonneg_left (hx.2 j).2 hp.le
  change (-1:ℝ) < t * x j ∧ t * x j < 1
  constructor <;> linarith

theorem minimum_le_integral {x : Fin n → ℝ} (hx : Good x) :
    minimum n ≤ integral x := by
  refine csInf_le ⟨0, ?_⟩ ⟨x,hx,rfl⟩
  rintro _ ⟨y,_,rfl⟩
  rw [integral_eq_sum_ratios]
  exact Finset.sum_nonneg (fun j _ =>
    div_nonneg (numeratorIntegral_pos y j).le (abs_nonneg _))
#print axioms lower_bound_closed
end Leb
