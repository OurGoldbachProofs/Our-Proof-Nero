import Mathlib

namespace Q484.JointCrystal

theorem curveBoxGermSymm {A B : Type*} [AddGroup A] [AddZeroClass B]
    (d : A → A → B) (zeroLeft : ∀ x, d 0 x = 0) (zeroRight : ∀ x, d x 0 = 0)
    (cocycle : ∀ x y z, d x y + d (x+y) z = d y z + d x (y+z))
    (generic : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y → d x y = d y x)
    (x y : A) : d x y = d y x := by
  by_cases hx : x = 0
  · rw [hx,zeroLeft,zeroRight]
  by_cases hy : y = 0
  · rw [hy,zeroLeft,zeroRight]
  by_cases he : x = y
  · rw [he]
  by_cases hn : x = -y
  · subst x
    simpa only [neg_add_cancel,add_neg_cancel,zeroLeft,zeroRight,add_zero]
      using cocycle (-y) y (-y)
  exact generic x y hx hy he hn

end Q484.JointCrystal

