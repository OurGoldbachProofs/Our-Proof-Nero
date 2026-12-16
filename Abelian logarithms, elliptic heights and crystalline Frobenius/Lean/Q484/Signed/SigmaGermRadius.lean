import Q484.Signed.SigmaGerm
import Q484.Signed.SigmaRadius


namespace Q484.Signed
open PowerSeries Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
private theorem germ_sum_bound {J : Type*} (s : Finset J) (f : J → K)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ s, ‖f j‖ ≤ r) : ‖∑ j ∈ s, f j‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

private theorem germ_division {v u : PowerSeries K} {M R : ℝ}
    (hm : 0 < M) (hr : 0 < R) (h0 : constantCoeff u = 1)
    (hu : ∀ n, n ≠ 0 → ‖coeff n u‖ ≤ R ^ n)
    (hv : ∀ n, ‖coeff n (v * u)‖ ≤ M * R ^ n) (n : ℕ) :
    ‖coeff n v‖ ≤ M * R ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [show v = v * u + v * (1 - u) by ring, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv n) ?_)
    rw [coeff_mul]
    apply germ_sum_bound _ _ (by positivity)
    rintro ⟨i,j⟩ hij
    have he : i + j = n := by simpa using hij
    change ‖coeff i v * coeff j (1 - u)‖ ≤ _
    by_cases hj : j = 0
    · rw [hj, coeff_zero_eq_constantCoeff, map_sub, map_one, h0, sub_self, mul_zero, norm_zero]; positivity
    rw [norm_mul, map_sub, coeff_one, ite_eq_right hj, zero_sub, norm_neg]
    refine (mul_le_mul (ih i (by omega)) (hu j hj) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc, ← pow_add, he]

omit [IsUltrametricDist K] in
private theorem germ_shift {f : PowerSeries K} {A B : ℝ}
    (h : ∀ n, ‖coeff n f‖ ≤ A * B ^ n) (m n : ℕ) :
    ‖coeff (n + m) f‖ ≤ (1 + |A| * |B| ^ m) * |B| ^ n := by
  have h' : ‖coeff (n + m) f‖ ≤ |A| * |B| ^ (n + m) := by
    simpa [abs_mul, abs_pow] using (h _).trans (le_abs_self (A * B ^ (n + m)))
  rw [Nat.add_comm n m, pow_add, ← mul_assoc] at h'
  rw [Nat.add_comm m n] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable [CompleteSpace K] [CharZero K]

theorem sigma_germ_inverse_radius {w u : PowerSeries K} {A B : ℝ}
    (hb : 0 < B) (h : ∀ i, ‖coeff i w‖ ≤ A * B ^ i)
    (hw : w = X^3*u) (hu : constantCoeff u = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, ‖coeff n u⁻¹‖ ≤ 1 * R ^ n := by
  have inv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by rw [hu]; exact one_ne_zero)
  let M := 1 + |A| * |B| ^ 3
  let R := M * |B|
  have hm : 1 ≤ M := by unfold M; exact le_add_of_nonneg_right (by positivity)
  have hm' : 0 < M := by linarith
  have hr : 0 < R := by unfold R; positivity
  have bound (n : ℕ) (hn : n ≠ 0) : ‖coeff n u‖ ≤ R ^ n := by
    have e := germ_shift (f := w) (A := A) (B := B) h 3 n
    rw [hw,coeff_X_pow_mul] at e
    unfold R
    rw [mul_pow]
    exact e.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hm hn) (by positivity))
  have ib (n : ℕ) : ‖coeff n u⁻¹‖ ≤ 1 * R ^ n := by
    refine germ_division (v := u⁻¹) zero_lt_one hr hu bound ?_ n
    intro i
    rw [mul_comm,inv,coeff_one]
    split_ifs with hi
    · subst i
      simp
    · rw [norm_zero]; positivity
  exact ⟨R,hr,ib⟩
end Q484.Signed

