import Mathlib

namespace Q484.JointCrystal

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Infinite A]

theorem curveBoxSigmaExtend (f : A → B) (zero : f 0 = 0)
    (add : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y → f (x + y) = f x + f y)
    (x y : A) : f (x + y) = f x + f y := by
  by_cases hx : x = 0
  · simp [hx,zero]
  by_cases hy : y = 0
  · simp [hy,zero]
  let bad : Fin 6 → A := ![0,y,-y,x-y,x+y,-(x+y)]
  have miss : ¬ Function.Surjective bad := by
    intro sur
    have h := Set.finite_range bad
    rw [Set.range_eq_univ.mpr sur] at h
    exact Set.infinite_univ h
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨r,hr⟩ := miss
  have h0 : 0 ≠ r := hr 0
  have h1 : y ≠ r := hr 1
  have h2 : -y ≠ r := hr 2
  have h3 : x-y ≠ r := hr 3
  have h4 : x+y ≠ r := hr 4
  have h5 : -(x+y) ≠ r := hr 5
  have e₁ := add y r hy h0.symm h1 (fun h => h2 (by rw [h,neg_neg]))
  have e₂ := add x (y+r) hx (fun h => h2 (by rw [eq_neg_of_add_eq_zero_left h,neg_neg]))
    (fun h => h3 (by rw [h]; abel))
    (fun h => h5 (by rw [h]; abel))
  have e₃ : f (x+y+r) = f (x+y) + f r := by
    by_cases hxy : x+y = 0
    · simp [hxy,zero]
    exact add _ _ hxy h0.symm h4 (fun h => h5 (by rw [h,neg_neg]))
  rw [add_assoc,e₂,e₁,← add_assoc] at e₃
  exact (add_right_cancel e₃).symm


theorem curveBoxSigmaExtendAlong {G : Type*} [AddCommGroup G]
    (l : A →+ G) (hl : Function.Injective l) (f : A → B) (zero : f 0 = 0)
    (add : ∀ x y, l x ≠ 0 → l y ≠ 0 → l x ≠ l y → l x ≠ -(l y) →
      f (x+y) = f x + f y) (x y : A) : f (x+y) = f x + f y := by
  refine curveBoxSigmaExtend f zero ?_ x y
  intro a b ha hb ne op
  exact add a b (fun h => ha (hl (h.trans (map_zero l).symm)))
    (fun h => hb (hl (h.trans (map_zero l).symm))) (fun h => ne (hl h))
    (fun h => op (hl (h.trans (map_neg l b).symm)))

end Q484.JointCrystal
