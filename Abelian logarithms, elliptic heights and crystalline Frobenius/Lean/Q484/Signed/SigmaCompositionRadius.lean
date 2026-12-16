import Q484.Local.Factorial

namespace Q484.Signed

open PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem sigma_sum_bound {ι : Type*} (s : Finset ι) (u : ι → K)
    {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i ∈ s, ‖u i‖ ≤ r) : ‖∑ i ∈ s, u i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hu i (by simp)) (ih fun j hj => hu j (by simp [hj])))

private theorem sigma_finsum_bound (u : ℕ → K) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i, ‖u i‖ ≤ r) : ‖∑ᶠ i, u i‖ ≤ r := by
  classical
  by_cases h : (Function.support u).Finite
  · rw [finsum_eq_sum_of_support_subset u (show Function.support u ⊆ ↑h.toFinset by simp)]
    exact sigma_sum_bound _ _ hr fun i _ => hu i
  · rw [finsum_of_infinite_support h, norm_zero]
    exact hr

private theorem sigma_power_bound {f : PowerSeries K} {P D : ℝ}
    (hP : 0 < P) (hD : 0 < D) (hf : ∀ n, P * ‖coeff n f‖ ≤ D ^ n)
    (k n : ℕ) : P ^ k * ‖coeff n (f ^ k)‖ ≤ D ^ n := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 0
    · simp [h]
    · simp [coeff_one, h, pow_nonneg hD.le]
  | succ k ih =>
    rw [pow_succ f, coeff_mul, mul_comm, ← le_div_iff₀ (by positivity : 0 < P ^ (k+1))]
    apply sigma_sum_bound _ _ (by positivity)
    rintro ⟨i,j⟩ hij
    have h : i + j = n := by simpa using hij
    rw [le_div_iff₀ (by positivity : 0 < P ^ (k+1)), norm_mul, pow_succ, ← h, pow_add]
    convert mul_le_mul (ih i) (hf j) (by positivity) (by positivity) using 1
    ring

theorem sigma_composition_radius (p : ℕ) [hp : Fact p.Prime] {K : Type*}
    [NormedField K] [CharZero K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {f : PowerSeries K} {A B : ℝ} (h0 : constantCoeff f = 0)
    (ha : ∀ n, ‖coeff n f‖ ≤ A * B ^ n) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n,
      ‖coeff n (PowerSeries.subst f (PowerSeries.exp K))‖ ≤ C * D ^ n := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  let D := (1 + (p : ℝ) * |A|) * (1 + |B|)
  have hd : 0 < D := by unfold D; positivity
  have hf (n : ℕ) : (p : ℝ) * ‖coeff n f‖ ≤ D ^ n := by
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff, h0]
    have hab : ‖coeff n f‖ ≤ |A| * |B| ^ n := by
      simpa [abs_mul, abs_pow] using (ha n).trans (le_abs_self (A * B ^ n))
    refine (mul_le_mul_of_nonneg_left hab hp'.le).trans ?_
    unfold D
    rw [← mul_assoc, mul_pow]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (show (p : ℝ) * |A| ≤ 1 + (p : ℝ) * |A| by linarith).trans
        (le_self_pow₀ (by simp; positivity) hn)
    · exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  refine ⟨1, D, one_pos, hd, fun n => ?_⟩
  rw [one_mul, coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  apply sigma_finsum_bound _ (by positivity)
  intro k
  rw [coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, one_div, norm_mul]
  exact (mul_le_mul_of_nonneg_right (Q484.Local.local_inverse_factorial_le p K k)
    (norm_nonneg _)).trans (sigma_power_bound hp' hd hf k n)

end Q484.Signed

