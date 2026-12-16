import Q484.Local.ArchGrid

namespace Q484.Tubes
open MeasureTheory Q484.Local
open scoped ENNReal

/-- Each bad translate contributes its entire half-open cell inside the
widened sublevel set, with the measure restricted to the unit cube. -/
theorem archGrid_bad_fraction {G : Type*} {d N : ℕ}
    (hN : 0 < N) (e : G ≃ (Fin d → Fin N))
    (f : (Fin d → ℝ) → ℝ) (L δ η : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (s : Finset G)
    (hs : ∀ i ∈ s, ∃ y, dist (fun k => (e i k).val / (N : ℝ)) y ≤ δ ∧ f y ≤ η)
    (V : ℝ) (hV : 0 ≤ V)
    (hvol : Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
      (Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1) ∩
        {x | f x ≤ η + L * (1 / (N : ℝ) + δ)}) ≤ ENNReal.ofReal V) :
    (s.card : ℝ) / (N : ℝ) ^ d ≤ V := by
  have pack : (s.card : ℝ≥0∞) * (ENNReal.ofReal (1 / (N : ℝ))) ^ d ≤
      ENNReal.ofReal V := by
    refine le_trans ?_ hvol
    refine arch_cell_packing _ (fun i => archCubeCell (e i))
      (fun i => archCubeCell_measurable (e i))
      (fun i j hij => archCubeCell_disjoint (e i) (e j) (e.injective.ne hij))
      _ (fun i => (archCubeCell_volume (e i)).ge) s _ ?_
    intro i hi x hx
    constructor
    · rw [← archCubeCell_cover (d := d) hN]
      exact Set.mem_iUnion.mpr ⟨e i, hx⟩
    · obtain ⟨y, hy, fy⟩ := hs i hi
      have h := (dist_triangle x _ y).trans
        (add_le_add (archCubeCell_radius (e i) x hx) hy)
      change f x ≤ η + L * (1 / (N : ℝ) + δ)
      linarith only [fy, (hlip x y).trans (mul_le_mul_of_nonneg_left h hL)]
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top pack
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hV,
    div_pow, one_pow, ← mul_div_assoc, mul_one] at bound
  exact bound

end Q484.Tubes
