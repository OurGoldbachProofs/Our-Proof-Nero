import Mathlib

open scoped NNReal
open Metric

namespace Q484.Tubes

theorem periodicLipschitz {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hper : ∀ (x : Fin d → ℝ) (z : Fin d → ℤ), f (fun i => x i + (z i : ℝ)) = f x)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L f K) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨L, hL⟩ := hloc (closedBall 0 2) (isCompact_closedBall _ _)
  let shift (x : Fin d → ℝ) : Fin d → ℝ := fun i => ((-⌊x i⌋ : ℤ) : ℝ)
  have hval (x y : Fin d → ℝ) : f (y + shift x) = f y :=
    hper y (fun i => -⌊x i⌋)
  have hb (x : Fin d → ℝ) (i : Fin d) :
      0 ≤ (x + shift x) i ∧ (x + shift x) i ≤ 1 := by
    simp only [Pi.add_apply, shift, Int.cast_neg]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  have hunit (x : Fin d → ℝ) : dist (x + shift x) 0 ≤ 1 := by
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hb x i).1]
    exact (hb x i).2
  have hmem (x : Fin d → ℝ) : x + shift x ∈ closedBall (0 : Fin d → ℝ) 2 :=
    mem_closedBall.mpr ((hunit x).trans (by norm_num))
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases h : dist x y ≤ 1
  · have hy : y + shift x ∈ closedBall (0 : Fin d → ℝ) 2 := by
      apply mem_closedBall.mpr
      refine (dist_triangle _ (x + shift x) _).trans ?_
      rw [dist_add_right, dist_comm y x]
      linarith [hunit x]
    have H : dist (f (x + shift x)) (f (y + shift x)) ≤
        (L : ℝ) * dist (x + shift x) (y + shift x) := by
      apply hL.dist_le_mul <;> first | exact hmem x | exact hy
    rwa [hval, hval, dist_add_right] at H
  · have hxy : dist (x + shift x) (y + shift y) ≤ 1 := by
      apply (dist_pi_le_iff zero_le_one).mpr
      intro i
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hb x i).1, (hb x i).2, (hb y i).1, (hb y i).2]
    have H : dist (f (x + shift x)) (f (y + shift y)) ≤
        (L : ℝ) * dist (x + shift x) (y + shift y) := by
      apply hL.dist_le_mul <;> exact hmem _
    rw [hval, hval] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hxy.trans (le_of_not_ge h)) L.coe_nonneg)

end Q484.Tubes
