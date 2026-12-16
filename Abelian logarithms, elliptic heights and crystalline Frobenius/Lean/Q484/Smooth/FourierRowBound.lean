import Q484.FourierCut.GridPhysical

namespace Q484.Smooth

noncomputable def fourierRowBound {d : ℕ} (v : Fin d → Fin d → ℂ) : ℝ :=
  1 + ∑ i, (∑ j, ‖v i j‖) * (2 * Real.pi)

theorem fourierRowBound_spec {d : ℕ} (v : Fin d → Fin d → ℂ) :
    0 < fourierRowBound v ∧ ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ fourierRowBound v := by
  unfold fourierRowBound
  constructor
  · positivity
  intro i
  exact (Finset.single_le_sum (f := fun i => (∑ j, ‖v i j‖) * (2 * Real.pi))
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

end Q484.Smooth
