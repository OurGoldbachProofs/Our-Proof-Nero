import Mathlib

namespace Q473Plus.Lie.Triple

theorem detect_triple {A : Type*} [NormedField A] [IsUltrametricDist A]
    {π a b c u v w : A} {r : ℝ}
    (hπ : ‖π‖ = r) (hr : 0 < r) (hr1 : r < 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (he : ‖a * u + b * v + c * w - π ^ 2‖ ≤ r ^ 12) :
    r ≤ ‖a / π‖ ∨ r ≤ ‖b / π‖ ∨ r ≤ ‖c / π‖ := by
  by_contra! h
  have small (x y : A) (hx : ‖x / π‖ < r) (hy : ‖y‖ ≤ 1) :
      ‖x * y‖ < r ^ 2 := by
    rw [norm_div, hπ, div_lt_iff₀ hr] at hx
    rw [norm_mul, sq]
    exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans_lt hx
  have add (x y : A) (hx : ‖x‖ < r ^ 2) (hy : ‖y‖ < r ^ 2) :
      ‖x + y‖ < r ^ 2 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  have hs := add _ _ (add _ _ (small a u h.1 hu) (small b v h.2.1 hv))
    (small c w h.2.2 hw)
  have herr : ‖-(a * u + b * v + c * w - π ^ 2)‖ < r ^ 2 := by
    rw [norm_neg]
    refine he.trans_lt ((pow_le_pow_of_le_one hr.le hr1.le (by decide : 3 ≤ 12)).trans_lt ?_)
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) hr1
  have hbad := add _ _ hs herr
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_pow, hπ] at hbad
  exact (lt_irrefl _) hbad

end Q473Plus.Lie.Triple

