import Mathlib

namespace Q484.Tubes

lemma homogenized_inverse {R : Type*} [CommRing R] (φ : R →+* ℂ)
    (δ : R) (h : ℂ) (k : ℕ) {η : ℝ} (hη : 0 < η) (hh : ‖h‖ ≤ 1)
    (hd : 4 * η ≤ ‖φ δ * h^k‖) :
    φ δ ≠ 0 ∧ ‖(φ δ)⁻¹‖ ≤ (4 * η)⁻¹ := by
  rw [norm_mul, norm_pow] at hd
  have hl := hd.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hh))
  have ht : 0 < 4 * η := by positivity
  refine ⟨norm_pos_iff.mp (ht.trans_le hl), ?_⟩
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le ht hl

lemma standard_inverse (h : ℂ) {η : ℝ} (hη : 0 < η) (hh : 4 * η ≤ ‖h‖) :
    h ≠ 0 ∧ ‖h⁻¹‖ ≤ (4 * η)⁻¹ := by
  have ht : 0 < 4 * η := by positivity
  refine ⟨norm_pos_iff.mp (ht.trans_le hh), ?_⟩
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le ht hh

end Q484.Tubes

