import Mathlib

namespace Q484.Height

theorem bernardi_mixed_product {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (X Y b₂ b₄ b₆ b₈ : K) (hx : v X < 0) (hy : 0 ≤ v Y)
    (h₂ : 0 ≤ v b₂) (h₄ : 0 ≤ v b₄) (h₆ : 0 ≤ v b₆) (h₈ : 0 ≤ v b₈) :
    v X + v X ≤ v (X^2*Y^2 - b₄*X*Y - b₆*(X+Y) - b₈) ∧
    v X + v X ≤ v (2*X*Y*(X+Y) + b₂*X*Y + b₄*(X+Y) + b₆) ∧
    v ((X-Y)^2) = v X + v X := by
  have plus {a b : K} {t : WithTop ℤ} (ha : t ≤ v a) (hb : t ≤ v b) : t ≤ v (a+b) :=
    (le_min ha hb).trans (v.map_add a b)
  have minus {a b : K} {t : WithTop ℤ} (ha : t ≤ v a) (hb : t ≤ v b) : t ≤ v (a-b) := by
    rw [sub_eq_add_neg]
    exact plus ha (by rwa [v.map_neg])
  have left {a b : K} (ha : 0 ≤ v a) : v b ≤ v (a*b) := by
    rw [v.map_mul]
    exact le_add_of_nonneg_left ha
  have xy {a : K} (ha : 0 ≤ v a) : v X ≤ v (a*X*Y) := by
    rw [v.map_mul]
    exact (left ha).trans (le_add_of_nonneg_right hy)
  have sum : v (X+Y) = v X := by
    apply AddValuation.map_add_eq_of_lt_left
    exact hx.trans_le hy
  have two : 0 ≤ v (2 : K) := by
    rw [← one_add_one_eq_two]
    exact plus v.map_one.ge v.map_one.ge
  have small : v X + v X ≤ v X := add_le_of_nonpos_right hx.le
  have neg : v X + v X ≤ 0 := small.trans hx.le
  refine ⟨minus (minus (minus ?_ (small.trans (xy h₄))) ?_) (neg.trans h₈),
    plus (plus (plus ?_ (small.trans (xy h₂))) ?_) (neg.trans h₆), ?_⟩
  · simp only [sq, v.map_mul]
    exact le_add_of_nonneg_right (add_nonneg hy hy)
  · exact small.trans (sum.ge.trans (left h₆))
  · rw [v.map_mul, sum]
    exact add_le_add (xy two) le_rfl
  · exact small.trans (sum.ge.trans (left h₄))
  · have sub : v (X-Y) = v X := by
      rw [sub_eq_add_neg]
      apply AddValuation.map_add_eq_of_lt_left
      rw [v.map_neg]
      exact hx.trans_le hy
    rw [sq, v.map_mul, sub]

end Q484.Height
