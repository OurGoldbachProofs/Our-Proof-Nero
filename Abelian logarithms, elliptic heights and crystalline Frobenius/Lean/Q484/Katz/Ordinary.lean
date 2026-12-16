import Q484.Katz.UnitRoot

namespace Q484.Katz
open Q484.Crystal

variable {K : Type*} [NormedField K]

/-- A geometric version of (7.1), with the slope-zero condition explicit. -/
def unitCoordinate (M : Matrix (Fin 2) (Fin 2) K) (x : K) : Prop :=
  ∃ u : K, ‖u‖ = 1 ∧ KatzEigen M u x

theorem unitCoordinate_unique {M : Matrix (Fin 2) (Fin 2) K} (hd : ‖M.det‖ < 1)
    {x y : K} (hx : unitCoordinate M x) (hy : unitCoordinate M y) : x = y := by
  obtain ⟨u,hu,hu₀,hu₁⟩ := hx
  obtain ⟨v,hv,hv₀,hv₁⟩ := hy
  by_contra h
  have he : M.det = u * v := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [Matrix.det_fin_two]
    linear_combination (M 1 0 * y + M 1 1) * hu₀ -
      (M 1 0 * x + M 1 1) * hv₀ + u * x * hv₁ - v * y * hu₁
  rw [he,norm_mul,hu,hv,one_mul] at hd
  exact (lt_irrefl _) hd

theorem generator_unitCoordinate {M : Matrix (Fin 2) (Fin 2) K}
    {w : Fin 2 → K} (hw : w 1 ≠ 0) {u : K} (hu : ‖u‖ = 1)
    (he : M.mulVec w = u • w) : unitCoordinate M (w 0 / w 1) := by
  have row (i : Fin 2) : M i 0 * w 0 + M i 1 * w 1 = u * w i := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun he i
  refine ⟨u,hu,?_,?_⟩
  · apply mul_right_cancel₀ hw
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw, mul_assoc, div_mul_cancel₀ _ hw]
    exact row 0
  · apply mul_right_cancel₀ hw
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw]
    exact row 1

end Q484.Katz
