import Q484.Spectral.StationScale

namespace Q484.Spectral

noncomputable def stationAbscissa (s : ℕ) (U : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else 1/2 - ((s : ℝ) - i) * (U^3)⁻¹ / s

theorem stationAbscissa_bounds {s : ℕ} {U : ℝ}
    (hs : 0 < s) (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U) :
    let x := stationAbscissa s U
    x 0 = 0 ∧ x s = 1/2 ∧
    (∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U^3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2) ∧
    (∀ i < s, (U^4)⁻¹ ≤ x (i+1) - x i) ∧
    (∀ i < s, x i ≤ x (i+1)) := by
  intro x
  have hp : 0 < U := by linarith
  have hn : 0 < (s : ℝ) := by exact_mod_cast hs
  have small : (U^3)⁻¹ ≤ 1/4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show 4 ≤ U by linarith).trans (le_self_pow₀ (by linarith) (by decide)))
  have h0 : x 0 = 0 := by simp [x, stationAbscissa]
  have hx (i : ℕ) (hi : i < s) :
      0 ≤ x (i+1) ∧ 1/2 - (U^3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2 := by
    have hi' : ((i+1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hi
    have h1 : 0 ≤ ((s : ℝ) - ((i+1 : ℕ) : ℝ)) * (U^3)⁻¹ / s :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hi') (by positivity)) hn.le
    have h2 : ((s : ℝ) - ((i+1 : ℕ) : ℝ)) * (U^3)⁻¹ / s ≤ (U^3)⁻¹ := by
      rw [div_le_iff₀ hn, mul_comm (U^3)⁻¹]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    unfold x stationAbscissa
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    constructor
    · linarith only [h2, small]
    exact ⟨sub_le_sub_left h2 _, sub_le_self _ h1⟩
  have step (i : ℕ) (hi : i < s) : (U^4)⁻¹ ≤ x (i+1) - x i := by
    by_cases h : i = 0
    · subst i
      have h4 : (U^4)⁻¹ ≤ (U^3)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < U^3)
          (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 4))
      linarith only [h0, (hx 0 hi).2.1, small, h4]
    have he : x (i+1) - x i = (U^3)⁻¹ / s := by
      simp only [x, stationAbscissa, ite_eq_right (Nat.succ_ne_zero i), ite_eq_right h,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [he, le_div_iff₀ hn]
    refine (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ (U^4)⁻¹)).trans_eq ?_
    field_simp
  exact ⟨h0, by simp [x, stationAbscissa, hs.ne'], hx, step,
    fun i hi => sub_nonneg.mp ((by positivity : 0 ≤ (U^4)⁻¹).trans (step i hi))⟩

end Q484.Spectral
