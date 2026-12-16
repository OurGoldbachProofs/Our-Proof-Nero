import Q484.Mixed.Places

namespace Q484.Mixed

open NumberField

theorem toricCost_all_rows {F R : Type*} [Field F] [NumberField F]
    (s : Finset (FinitePlace F)) (rows : Finset R) (hr : rows.Nonempty)
    {N : ℕ} (hN : 0 < N) (j : R → ℕ) (hj : ∀ r ∈ rows, j r ≤ N)
    (y : R → F) {α : F} (ha : α ≠ 0) (he : ∀ r ∈ rows, y r ^ N = α ^ j r) :
    (∑ v ∈ s, 1 / (Module.finrank ℚ F : ℝ) *
      rows.sup' hr (fun r => toricCost v.1 (y r))) +
    (∑ v : InfinitePlace F, (v.mult : ℝ) / (Module.finrank ℚ F : ℝ) *
      rows.sup' hr (fun r => toricCost v.1 (y r))) ≤
    (∑ v ∈ s, 1 / (Module.finrank ℚ F : ℝ) * |Real.log (v α)|) +
    (∑ v : InfinitePlace F, (v.mult : ℝ) / (Module.finrank ℚ F : ℝ) *
      |Real.log (v α)|) := by
  apply add_le_add
  · exact toricCost_weighted_rows s rows hr (fun v => v.1)
      (fun _ => 1 / (Module.finrank ℚ F : ℝ))
      (fun _ _ => by positivity) hN j hj y ha he
  · exact toricCost_weighted_rows (Finset.univ : Finset (InfinitePlace F)) rows hr
      (fun v => v.1) (fun v => (v.mult : ℝ) / (Module.finrank ℚ F : ℝ))
      (fun _ _ => by positivity) hN j hj y ha he

end Q484.Mixed
