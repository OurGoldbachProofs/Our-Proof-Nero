import Q484.Readout.WordDegree
import Q484.Readout.GeometricJet

namespace Q484.Readout
open Q484.Arch

variable {d : ℕ} (a : (Σ n : ℕ, Fin n → Fin d) → ℂ) {W r : ℝ}
    (hr : 0 < r)
    (bound : ∀ n (v : Fin d → ℂ), ‖v‖ ≤ 1 →
      ‖∑ u : Fin n → Fin d, a ⟨n,u⟩ * ∏ j, v (u j)‖ * r ^ n ≤ W)

include hr bound in
theorem collectWords_bound (k : Fin d → ℕ) :
    ‖collectWords a k‖ ≤ W / r ^ (∑ i, k i) := by
  rw [collectWords_eq_wordCoefficient]
  let n := ∑ i, k i
  let b := fun u : Fin n → Fin d => a ⟨n,u⟩
  let s := insert k (Finset.univ.image (fun u : Fin n → Fin d => wordIndex ⟨n,u⟩))
  have hs (u : Fin n → Fin d) : wordIndex ⟨n,u⟩ ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  apply polycircle_sum_coeff_le s (wordCoefficient b) k (Finset.mem_insert_self _ _)
  intro v hv
  rw [wordCoefficient_sum b s hs v]
  exact (le_div_iff₀ (pow_pos hr n)).mpr
    (bound n v ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (hv i).le)))

include hr bound in
theorem collectWords_summable (z : Fin d → ℂ) (hz : ‖z‖ < r) :
    Summable (fun k => collectWords a k * ∏ i, z i ^ k i) := by
  have hq := geometricJet_summable d (div_nonneg (norm_nonneg z) hr.le)
    ((div_lt_one hr).mpr hz)
  refine Summable.of_norm_bounded (hq.mul_left W) (fun k => ?_)
  rw [norm_mul, norm_prod]
  have hprod : (∏ i, ‖z i ^ k i‖) ≤ ‖z‖ ^ (∑ i, k i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
  refine (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (collectWords_bound a hr bound k)
    (pow_nonneg (norm_nonneg z) _)).trans ?_
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]

end Q484.Readout
