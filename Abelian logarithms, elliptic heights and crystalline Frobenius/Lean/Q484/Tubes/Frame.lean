import Mathlib

namespace Q484.Tubes

/-- Compactness supplies one lower bound for the frame metric times the
absolute value of the holomorphic unit, simultaneously on all fibres. -/
lemma frame_bound {X : Type*} [TopologicalSpace X] {S : Set X} (hc : IsCompact S)
    (hne : S.Nonempty) (frame : X → ℝ) (unit : X → ℂ)
    (hf : ContinuousOn frame S) (hu : ContinuousOn unit S)
    (hpos : ∀ x ∈ S, 0 < frame x) (hn : ∀ x ∈ S, unit x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ (u : ℕ) (z : ℂ) (r : Fin u → ℂ),
      c * (∏ i, ‖z - r i‖) ≤ frame x * ‖unit x * ∏ i, (z - r i)‖ := by
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hne (hf.mul hu.norm)
  refine ⟨frame y * ‖unit y‖, mul_pos (hpos y hy) (norm_pos_iff.mpr (hn y hy)), ?_⟩
  intro x hx u z r
  rw [norm_mul, norm_prod, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hmin hx) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end Q484.Tubes
