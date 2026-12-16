import Q484.Criterion.CorrectedSamples

namespace Q484.PositiveSection

theorem block_error {J : Type} [Fintype J] {T ε : ℝ} (hT : 1 ≤ T) (hε : 0 ≤ ε)
    (p f : J → ℂ) (hf : ∀ j, ‖f j‖ + ε ≤ T)
    (he : ∀ j, ‖p j - f j‖ ≤ ε) :
    ‖(∏ j, p j) - ∏ j, f j‖ ≤ (Fintype.card J : ℝ) * ε * T ^ Fintype.card J := by
  let e := (Fintype.equivFin J).symm
  have hp (j : J) : ‖p j‖ ≤ T := by
    calc
      _ = ‖p j - f j + f j‖ := by rw [sub_add_cancel]
      _ ≤ ‖p j - f j‖ + ‖f j‖ := norm_add_le _ _
      _ ≤ ε + ‖f j‖ := add_le_add (he j) le_rfl
      _ ≤ T := by rw [add_comm]; exact hf j
  have q := Q484.Criterion.corrected_product_error hT hε (Fintype.card J)
    (fun i => p (e i)) (fun i => f (e i)) (fun i => hp _)
    (fun i => (le_add_of_nonneg_right hε).trans (hf (e i))) (fun i => he _)
  rw [Equiv.prod_comp e p, Equiv.prod_comp e f] at q
  exact q

end Q484.PositiveSection
