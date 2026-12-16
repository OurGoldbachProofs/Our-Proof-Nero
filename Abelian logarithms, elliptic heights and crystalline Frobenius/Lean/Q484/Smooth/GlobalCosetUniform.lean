import Q484.Smooth.GlobalCosetDirection
import Q484.Criterion.UniformCosetProjections

namespace Q484.Smooth
open Q484.Readout Matrix

variable {α σ : Type} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]
    {d w : ℕ}

/-- The common direction supplied by uniformCoset_projections, with the
row bound used by lattice_boxes_bound and its error against the input. -/
theorem globalCoset_uniform
    (M : α → Matrix (Fin d) (Fin d) ℂ) (h : (α → Fin d) → ℂ)
    (A : Matrix (α → Fin d) (Fin w) ℤ)
    (full : Finset σ) (j₀ : ↥full) (B₀ u : ↥full → Fin w → ℂ) (cost H : ℝ)
    (hc : ∀ j, B₀ j = B₀ j₀)
    (herr : ∀ j y, ‖gridLabelB full B₀ j y - gridLabelB full u j y‖ ≤
      cost * ∑ i, ‖(y i : ℂ)‖)
    (hbudget : ∀ g, ‖∑ i, (A g i : ℂ) * u j₀ i‖ +
      cost * ∑ i, ‖(A g i : ℂ)‖ ≤ H) :
    let V := B₀ j₀
    let h' := fun g => ∑ i, (A g i : ℂ) * V i
    B₀ = (fun _ => V) ∧ (∀ g, ‖h' g‖ ≤ H) ∧
    (∀ g, ‖h' g - globalFullTransform M h g‖ ≤
      cost * ∑ i, ‖(A g i : ℂ)‖ +
        ‖(∑ i, (A g i : ℂ) * u j₀ i) - globalFullTransform M h g‖) ∧
    ∀ (j : ↥full) (δ : (α → Fin d) → ℤ),
      gridLabelB full B₀ j (Aᵀ *ᵥ δ) = ∑ g, (δ g : ℂ) * h' g := by
  intro V h'
  refine ⟨funext hc, Q484.Criterion.uniformCoset_latticeBound full j₀ A B₀ u cost H
    herr hbudget, ?_, ?_⟩
  · intro g
    rw [← sub_add_sub_cancel (h' g) (gridLabelB full u j₀ (A g))
      (globalFullTransform M h g)]
    exact (norm_add_le _ _).trans (add_le_add (herr j₀ (A g)) le_rfl)
  · intro j δ
    change (∑ i, ((Aᵀ *ᵥ δ) i : ℂ) * B₀ j i) = _
    rw [hc j]
    simp only [h', V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring

end Q484.Smooth
