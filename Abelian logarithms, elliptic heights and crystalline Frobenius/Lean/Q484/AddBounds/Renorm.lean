import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart Q484.Main
namespace Q484.AddBounds

variable {I K L : Type} [Field K] [NormedField L] [IsUltrametricDist L]
  {X Z Y O : Spec (.of L) ⟶ space I K} {x z y o : I → L}

theorem renorm_close (hY : Normalized Y y) (hO : Normalized O o)
    {δ : ℝ} (hd : δ < 1) (hclose : ∀ i, ‖y i - o i‖ ≤ δ)
    {b : I} (hb : o b = 1) :
    ∃ y' : I → L, Normalized Y y' ∧ y' b = 1 ∧ ∀ i, ‖y' i - o i‖ ≤ δ := by
  have hdiff := hclose b
  rw [hb] at hdiff
  have hnorm : ‖y b‖ = 1 := by
    refine le_antisymm (hY.bound b) ?_
    by_contra! h
    have hlt := (IsUltrametricDist.norm_add_le_max (-(y b - 1)) (y b)).trans_lt
      (max_lt (by rw [norm_neg]; exact hdiff.trans_lt hd) h)
    rw [neg_sub, sub_add_cancel, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hne : y b ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)
  refine ⟨fun i => y i / y b, ?_, div_self hne, ?_⟩
  · refine ⟨?_, ⟨b, div_self hne⟩, ?_, ?_⟩
    · intro i
      rw [norm_div, hnorm, div_one]
      exact hY.bound i
    · intro i
      rw [div_ne_zero_iff, and_iff_left hne]
      exact hY.mem i
    · intro i hi j
      rw [hY.chart i hi j, div_mul_eq_mul_div]
  · intro i
    have hp : ‖o i * (y b - 1)‖ ≤ δ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hO.bound i)).trans hdiff
    have he : y i / y b - o i = ((y i - o i) + -(o i * (y b - 1))) / y b := by
      field_simp
      ring
    rw [he, norm_div, hnorm, div_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hclose i) (by rw [norm_neg]; exact hp))

theorem cross_le_large (hX : Normalized X x) (hZ : Normalized Z z)
    {δ : ℝ} (hd : 1 ≤ δ) (i j : I) : ‖x i * z j - x j * z i‖ ≤ δ := by
  have hp (a b : I) : ‖x a * z b‖ ≤ δ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hX.bound a)).trans ((hZ.bound b).trans hd)
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hp i j) (by rw [norm_neg]; exact hp j i))

end Q484.AddBounds
