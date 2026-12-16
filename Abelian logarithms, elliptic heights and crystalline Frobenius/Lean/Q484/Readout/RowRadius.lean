import Mathlib

namespace Q484.Readout

theorem rowRadius_geometric (n : ℕ) :
    HasSum (fun k : Fin n → ℕ => (1 / 2 : ℝ) ^ (∑ j, k j)) (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ m) 2 := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) using 1
      norm_num
    have hp := (summable_mul_of_summable_norm h0.summable.norm ih.summable.norm).hasSum
    rw [← tsum_mul_tsum_of_summable_norm h0.summable.norm ih.summable.norm,
      h0.tsum_eq, ih.tsum_eq, ← pow_succ'] at hp
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff.mp
    refine hp.congr_fun ?_
    rintro ⟨m, k⟩
    change (1 / 2 : ℝ) ^ (∑ i, (Fin.cons m k : Fin (n + 1) → ℕ) i) =
      (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (∑ i, k i)
    simp [Fin.sum_univ_succ, pow_add]

theorem rowRadius {n : ℕ} (a : (Fin n → ℕ) → ℂ) {H B : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ H * B ^ (∑ j, k j)) (hB : 1 ≤ B)
    (w : Fin n → ℂ) (hw : ‖w‖ ≤ 1 / (2 * B)) :
    ∃ z : ℂ, HasSum (fun k => a k * ∏ j, w j ^ k j) z ∧ ‖z‖ ≤ H * 2 ^ n := by
  have hH : 0 ≤ H := by simpa using (norm_nonneg _).trans (ha 0)
  have hb : 0 < B := by linarith
  have hbw : B * ‖w‖ ≤ 1 / 2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hw
    linarith
  have bound (k : Fin n → ℕ) :
      ‖a k * ∏ j, w j ^ k j‖ ≤ H * (1 / 2 : ℝ) ^ (∑ j, k j) := by
    rw [norm_mul, norm_prod]
    have hp : (∏ j, ‖w j ^ k j‖) ≤ ‖w‖ ^ (∑ j, k j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro j _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) _
    refine (mul_le_mul (ha k) hp (by positivity) (by positivity)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbw _) hH
  have hs := (rowRadius_geometric n).mul_left H
  have ht := Summable.of_norm_bounded hs.summable bound
  refine ⟨_, ht.hasSum, ?_⟩
  exact (norm_tsum_le_tsum_norm ht.norm).trans
    ((ht.norm.tsum_le_tsum bound hs.summable).trans_eq hs.tsum_eq)

end Q484.Readout
