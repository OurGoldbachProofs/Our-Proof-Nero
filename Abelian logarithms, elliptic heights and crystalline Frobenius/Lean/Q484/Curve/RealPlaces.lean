import Q484.Curve.ResidueOrder

namespace Q484.Curve
open NumberField NumberField.InfinitePlace

theorem descentRealRootGtOne {x : ℝ} (h : x ^ 5 = x ^ 3 + 1) : 1 < x := by
  by_contra! hx
  have he : x ^ 3 * (x ^ 2 - 1) = 1 := by linarith
  by_cases hn : x ≤ 0
  · have neg : x ^ 3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg x)]
    by_cases hl : x ≤ -1
    · have hs : 0 ≤ x ^ 2 - 1 := by nlinarith
      linarith [mul_nonpos_of_nonpos_of_nonneg neg hs]
    have hp : (-x) ^ 3 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by decide)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg x)]
  · have hs : x ^ 2 - 1 ≤ 0 := by nlinarith
    have hp : 0 ≤ x := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp 3) hs]

private theorem rootsOrdered {x y : ℝ} (hx : x ^ 5 = x ^ 3 + 1)
    (hy : y ^ 5 = y ^ 3 + 1) : x ≤ y := by
  by_contra! h
  have h1 := descentRealRootGtOne hy
  have h2 : 0 < y := by linarith
  have h3 : y ^ 3 < x ^ 3 := pow_lt_pow_left₀ h h2.le (by decide)
  have h4 : y ^ 2 - 1 < x ^ 2 - 1 := by nlinarith
  have hp := mul_lt_mul_of_pos_right h3 (show 0 < y ^ 2 - 1 by nlinarith)
  have hq := mul_lt_mul_of_pos_left h4 (show 0 < x ^ 3 from
    pow_pos (by linarith) _)
  linarith

theorem descentRealPlaces : nrRealPlaces DescentField = 1 := by
  classical
  have hd := card_add_two_mul_card_eq_rank DescentField
  rw [descentFieldDegree] at hd
  have h : nrRealPlaces DescentField ≤ 1 := by
    change Fintype.card {w : InfinitePlace DescentField // IsReal w} ≤ 1
    apply Fintype.card_le_one_iff.mpr
    intro v w
    have he : embedding_of_isReal v.property = embedding_of_isReal w.property := by
      apply AdjoinRoot.ringHom_ext
      · exact Subsingleton.elim _ _
      · have hroot (f : DescentField →+* ℝ) :
            f descentTheta ^ 5 = f descentTheta ^ 3 + 1 := by
          simpa using congrArg f descentThetaRelation
        exact le_antisymm (rootsOrdered (hroot _) (hroot _)) (rootsOrdered (hroot _) (hroot _))
    apply Subtype.ext
    ext x
    rw [← norm_embedding_of_isReal v.property, ← norm_embedding_of_isReal w.property, he]
  omega

theorem descentInfinitePlaces : Fintype.card (InfinitePlace DescentField) = 3 := by
  have hd := card_add_two_mul_card_eq_rank DescentField
  rw [descentFieldDegree, descentRealPlaces] at hd
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, descentRealPlaces]
  omega

end Q484.Curve
