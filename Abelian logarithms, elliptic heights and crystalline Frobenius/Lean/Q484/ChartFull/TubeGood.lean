import Q484.ChartFull.TubeUnion

namespace Q484.ChartFull

/-- A single deletion works simultaneously for all section norms. -/
theorem exists_wide_good {J H : Type} [Fintype J] [Fintype H] {d N : ℕ}
    (grid : J → H ≃ (Fin d → Fin N)) (f : J → (Fin d → ℝ) → ℝ)
    (b : J → Fin d → ℝ) (a η D : ℝ) (hη : 0 ≤ η)
    (bound : ∀ s : Finset H,
      (∀ x ∈ s, ∃ j, x ∈ enlargedRows (grid j) (f j) (b j) a (8 * η)) →
      (s.card : ℝ) / (N : ℝ)^d ≤ D) :
    ∃ s : Finset H, (s.card : ℝ) / (N : ℝ)^d ≤ D ∧
      ∀ x ∉ s, ∀ j,
        (∀ k, 8 * η < (grid j x k).val / (N : ℝ) ∧
          (grid j x k).val / (N : ℝ) < 1 - 8 * η) ∧
        ∀ (y : Fin d → ℝ) (t : ℝ), |a-t| ≤ η →
          dist (fun k => (grid j x k).val / (N : ℝ)) y ≤ η →
          4 * η < f j (y + t • b j) := by
  classical
  let s := Finset.univ.filter fun x => ∃ j, x ∈ enlargedRows (grid j) (f j) (b j) a (8 * η)
  refine ⟨s, bound s (fun _ hx => (Finset.mem_filter.mp hx).2), ?_⟩
  intro x hx j
  exact wide_retained (grid j) (f j) (b j) a η hη fun h =>
    hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h⟩)

end Q484.ChartFull
