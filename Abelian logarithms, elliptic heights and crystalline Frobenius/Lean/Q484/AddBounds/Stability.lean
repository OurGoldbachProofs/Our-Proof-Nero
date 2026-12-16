import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Q484.Main
namespace Q484.AddBounds

variable {I K L : Type} [Field K] [NormedField L]
  {x z y o : Spec (.of L) ⟶ space I K} {X Z Y : I → L}

/-- Section 3.2. A unit coordinate of the translated point transfers the
hyperplane lower bound through the cross differences. -/
theorem normalized_stability [IsUltrametricDist L]
    (hX : Normalized x X) (hZ : Normalized z Z) (i₀ : I) {c : ℝ}
    (hx : c ≤ ‖X i₀‖) (hcross : ∀ j, ‖X i₀ * Z j - X j * Z i₀‖ < c) :
    c ≤ ‖Z i₀‖ := by
  obtain ⟨j,hj⟩ := hZ.unit
  by_contra! h
  have hprod : ‖X j * Z i₀‖ < c := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hX.bound j)).trans_lt h
  have hlt := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (hcross j) hprod)
  rw [sub_add_cancel, hj, mul_one] at hlt
  exact (not_lt_of_ge hx) hlt

/-- A chart missing the origin cannot have a largest coordinate near the origin. -/
theorem norm_lt_one_of_origin_outside (hY : Normalized y Y) {i : I}
    (hy : inChart y i) (ho : inChart o i) {j : I} (hj : ¬ inChart o j)
    (hclose : ‖affineCoord y i hy j - affineCoord o i ho j‖ < 1) :
    ‖Y j‖ < 1 := by
  have hz : affineCoord o i ho j = 0 := not_ne_iff.mp (mt (affineCoord_ne o i ho j).mp hj)
  rw [hz, sub_zero] at hclose
  rw [hY.chart i hy j, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hY.bound i)).trans_lt hclose

theorem origin_mem_maximal (hY : Normalized y Y) {i : I}
    (hy : inChart y i) (ho : inChart o i)
    (hclose : ∀ j, ‖affineCoord y i hy j - affineCoord o i ho j‖ < 1)
    {j : I} (hj : ‖Y j‖ = 1) : inChart o j := by
  by_contra h
  exact (norm_lt_one_of_origin_outside hY hy ho h (hclose j)).ne hj

end Q484.AddBounds
