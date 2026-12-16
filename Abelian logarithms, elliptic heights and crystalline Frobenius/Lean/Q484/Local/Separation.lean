import Mathlib

namespace Q484.Local

variable {K ι κ σ : Type*} [NormedField K]

private theorem sep_sum_bound
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (f : κ → K) (s : Finset κ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (ultra _ _).trans (max_le (hf a) ih)

/-- Uniform translation, lines 885–897. The initial separation comes from
Scanlon (Main Theorem) or Corpet (Theorem 0.2). The affine addition graph
must supply the cross identities and bounded coefficients; the translation
parameter must be small enough for the displacement bound. -/
theorem normalized_shift_separation
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (X : ι → K) (Z : σ → ι → K) (i : ι)
    (s : Finset κ) (coeff : σ → ι → κ → K) (disp : σ → κ → K)
    {C δ c : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ δ) (small : C * δ < c)
    (sep : c ≤ ‖X i‖) (hx : ∀ j, ‖X j‖ ≤ 1)
    (hz : ∀ t, ∃ j, ‖Z t j‖ = 1)
    (hc : ∀ t j k, ‖coeff t j k‖ ≤ C)
    (hy : ∀ t k, ‖disp t k‖ ≤ δ)
    (cross : ∀ t j, X i * Z t j - X j * Z t i =
      ∑ k ∈ s, coeff t j k * disp t k) :
    ∀ t, c ≤ ‖Z t i‖ ∧ Z t i ≠ 0 := by
  intro t
  obtain ⟨j, hj⟩ := hz t
  have he : ‖X i * Z t j - X j * Z t i‖ ≤ C * δ := by
    rw [cross t j]
    apply sep_sum_bound ultra _ s (mul_nonneg hC hd)
    intro k
    rw [norm_mul]
    exact mul_le_mul (hc t j k) (hy t k) (norm_nonneg _) hC
  have hprod : ‖X j * Z t i‖ ≤ ‖Z t i‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hx j)
  have h := ultra (X i * Z t j - X j * Z t i) (X j * Z t i)
  rw [sub_add_cancel, norm_mul, hj, mul_one] at h
  have lower : c ≤ ‖Z t i‖ := by
    rcases le_max_iff.mp (sep.trans h) with hbad | hgood
    · exact (small.not_ge (hbad.trans he)).elim
    · exact hgood.trans hprod
  exact ⟨lower, norm_pos_iff.mp ((lt_of_le_of_lt (mul_nonneg hC hd) small).trans_le lower)⟩

end Q484.Local
