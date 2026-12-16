import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Q484.OnePlaceFull

variable {U V E J : Type*} [Fintype U] [Fintype V] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem conj_norm_sub (coord : U → V → E →L[ℂ] ℂ)
    (hn : ∀ x : E, ‖x‖ = ‖(WithLp.toLp 2 (fun j : U × V => coord j.1 j.2 x) :
      EuclideanSpace ℂ (U × V))‖)
    {X Y X' Y' : E}
    (hx : ∀ u v, coord u v X' = star (coord u v X))
    (hy : ∀ u v, coord u v Y' = star (coord u v Y)) :
    ‖X' - Y'‖ = ‖X - Y‖ := by
  rw [hn (X' - Y'), hn (X - Y), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro j _
  change ‖coord j.1 j.2 (X' - Y')‖ ^ 2 = ‖coord j.1 j.2 (X - Y)‖ ^ 2
  rw [map_sub, map_sub, hx, hy, ← star_sub, norm_star]

noncomputable def euclideanConj (x : EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 fun j => star (x j)

@[simp] theorem euclideanConj_apply (x : EuclideanSpace ℂ J) (j : J) :
    euclideanConj x j = star (x j) := rfl

theorem euclideanConj_norm_sub (x y : EuclideanSpace ℂ J) :
    ‖euclideanConj x - euclideanConj y‖ = ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro j _
  change ‖star (x j) - star (y j)‖ ^ 2 = ‖x j - y j‖ ^ 2
  rw [← star_sub, norm_star]

theorem proj_norm_le_one (j : J) :
    ‖(EuclideanSpace.proj j : EuclideanSpace ℂ J →L[ℂ] ℂ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖x j‖ ≤ ‖x‖
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (x j))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

end Q484.OnePlaceFull
