import Q484.Tubes.Cells

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

/-- At any fixed phase, translation changes the lift of the unit cube.
Pulling the translated cell union back by a translation preserves its
Lebesgue volume. -/
theorem phase_fraction {G : Type*} {d N : ℕ} (hN : 0 < N)
    (e : G ≃ (Fin d → Fin N)) (p : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (L δ η : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (s : Finset G)
    (hs : ∀ i ∈ s, ∃ y, dist ((fun k => (e i k).val / (N : ℝ)) + p) y ≤ δ ∧ f y ≤ η)
    (V : ℝ) (hV : 0 ≤ V)
    (hvol : Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
      ({x | x - p ∈ Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)} ∩
        {x | f x ≤ η + L * (1 / (N : ℝ) + δ)}) ≤ ENNReal.ofReal V) :
    (s.card : ℝ) / (N : ℝ) ^ d ≤ V := by
  refine archGrid_bad_fraction hN e (fun x => f (x + p)) L δ η hL ?_ s ?_ V hV ?_
  · intro x y
    simpa only [dist_add_right] using hlip (x+p) (y+p)
  · intro i hi
    obtain ⟨y,hy,hf⟩ := hs i hi
    refine ⟨y-p, ?_, by simpa only [sub_add_cancel] using hf⟩
    rwa [← dist_add_right _ _ p, sub_add_cancel]
  · rw [← measure_preimage_add_right (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) p] at hvol
    simpa only [Set.preimage_inter, Set.preimage_ofPred_eq, add_sub_cancel_right, Set.setOf_mem_eq] using hvol

end Q484.Tubes

