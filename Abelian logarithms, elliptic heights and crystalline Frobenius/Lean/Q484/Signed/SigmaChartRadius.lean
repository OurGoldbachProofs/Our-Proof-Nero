import Mathlib

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem chart_sum_bound {J : Type*} (s : Finset J) (f : J → K)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ s, ‖f j‖ ≤ r) : ‖∑ j ∈ s, f j‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

private theorem chart_division {v u : PowerSeries K} {M R : ℝ}
    (hm : 0 < M) (hr : 0 < R) (h0 : constantCoeff u = 1)
    (hu : ∀ n, n ≠ 0 → ‖coeff n u‖ ≤ R ^ n)
    (hv : ∀ n, ‖coeff n (v * u)‖ ≤ M * R ^ n) (n : ℕ) :
    ‖coeff n v‖ ≤ M * R ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [show v = v * u + v * (1 - u) by ring, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv n) ?_)
    rw [coeff_mul]
    apply chart_sum_bound _ _ (by positivity)
    rintro ⟨i,j⟩ hij
    have he : i + j = n := by simpa using hij
    change ‖coeff i v * coeff j (1 - u)‖ ≤ _
    by_cases hj : j = 0
    · rw [hj, coeff_zero_eq_constantCoeff, map_sub, map_one, h0, sub_self, mul_zero, norm_zero]; positivity
    rw [norm_mul, map_sub, coeff_one, ite_eq_right hj, zero_sub, norm_neg]
    refine (mul_le_mul (ih i (by omega)) (hu j hj) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc, ← pow_add, he]

omit [IsUltrametricDist K] in
private theorem chart_shift {f : PowerSeries K} {A B : ℝ}
    (h : ∀ n, ‖coeff n f‖ ≤ A * B ^ n) (m n : ℕ) :
    ‖coeff (n + m) f‖ ≤ (1 + |A| * |B| ^ m) * |B| ^ n := by
  have h' : ‖coeff (n + m) f‖ ≤ |A| * |B| ^ (n + m) := by
    simpa [abs_mul, abs_pow] using (h _).trans (le_abs_self (A * B ^ (n + m)))
  rw [Nat.add_comm n m, pow_add, ← mul_assoc] at h'
  rw [Nat.add_comm m n] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem sigma_chart_radius {t w u regular : PowerSeries K} {A B C D : ℝ}
    (ht : ∀ n, ‖coeff n t‖ ≤ A * B ^ n) (hw : ∀ n, ‖coeff n w‖ ≤ C * D ^ n)
    (he : (1 + X ^ 2 * regular) * w = X ^ 2 * t) (hu : w = X ^ 3 * u)
    (h0 : constantCoeff u = 1) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧ ∀ n, ‖coeff n regular‖ ≤ M * R ^ n := by
  let v := 1 + X ^ 2 * regular
  let M := 1 + |A| * |B| ^ 1
  let P := 1 + |C| * |D| ^ 3
  let R := 1 + |B| + P * |D|
  have hm : 0 < M := by unfold M; positivity
  have hp : 1 ≤ P := by unfold P; exact le_add_of_nonneg_right (by positivity)
  have hp' : 0 < P := by linarith
  have hr : 0 < R := by unfold R; positivity
  have ht' : t = X * (v * u) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := K)))
    rw [← he, hu]
    unfold v
    ring
  have hv (n : ℕ) : ‖coeff n (v * u)‖ ≤ M * R ^ n := by
    have h := chart_shift ht 1 n
    rw [ht', ← pow_one (X : PowerSeries K), coeff_X_pow_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (by unfold R; linarith [mul_nonneg hp'.le (abs_nonneg D)]) n) hm.le)
  have hb (n : ℕ) (hn : n ≠ 0) : ‖coeff n u‖ ≤ R ^ n := by
    have h := chart_shift hw 3 n
    rw [hu, coeff_X_pow_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ hp hn)
      (by positivity : 0 ≤ |D| ^ n)).trans ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by unfold R; linarith [abs_nonneg B]) _
  refine ⟨M * R ^ 2, R, by positivity, hr, fun n => ?_⟩
  have h := chart_division hm hr h0 hb hv (n + 2)
  unfold v at h
  rw [map_add, coeff_one, ite_eq_right (by omega), zero_add, coeff_X_pow_mul,
    pow_add, ← mul_assoc, mul_right_comm M] at h
  exact h

end Q484.Signed

