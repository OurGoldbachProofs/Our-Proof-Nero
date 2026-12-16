import Mathlib

namespace Q484.JointCrystal
variable {A G H K : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup K] [Infinite A]

theorem curveBoxGermMap (π : G →+ A) (sur : Function.Surjective π) (f : G → H)
    (vert : ∀ x y, π y = 0 → f (x+y) = f x + f y)
    (gen : ∀ x y, π x ≠ 0 → π y ≠ 0 → π x ≠ π y → π x ≠ -π y →
      f (x+y) = f x + f y) (x y : G) : f (x+y) = f x + f y := by
  have left (u v : G) (h : π u = 0) : f (u+v) = f u + f v := by
    rw [add_comm u v,vert v u h,add_comm]
  by_cases hx : π x = 0
  · exact left x y hx
  by_cases hy : π y = 0
  · exact vert x y hy
  let bad : Fin 6 → A := ![0,π y,-π y,π x-π y,π x+π y,-(π x+π y)]
  have miss : ¬ Function.Surjective bad := by
    intro h
    have fin := Set.finite_range bad
    rw [Set.range_eq_univ.mpr h] at fin
    exact Set.infinite_univ fin
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨t,ht⟩ := miss
  obtain ⟨r,rfl⟩ := sur t
  have h0 : 0 ≠ π r := ht 0
  have h1 : π y ≠ π r := ht 1
  have h2 : -π y ≠ π r := ht 2
  have h3 : π x-π y ≠ π r := ht 3
  have h4 : π x+π y ≠ π r := ht 4
  have h5 : -(π x+π y) ≠ π r := ht 5
  have e₁ := gen y r hy h0.symm h1 (fun h => h2 (by rw [h,neg_neg]))
  have e₂ : f (x+(y+r)) = f x + f (y+r) := by
    apply gen _ _ hx
    · rw [map_add]
      exact fun h => h2 (by rw [eq_neg_of_add_eq_zero_left h,neg_neg])
    · rw [map_add]
      exact fun h => h3 (by rw [h]; abel)
    · rw [map_add]
      exact fun h => h5 (by rw [h]; abel)
  have e₃ : f (x+y+r) = f (x+y) + f r := by
    by_cases hxy : π (x+y) = 0
    · exact left _ _ hxy
    apply gen _ _ hxy h0.symm
    · rw [map_add]; exact h4
    · rw [map_add]; exact fun h => h5 (by rw [h,neg_neg])
  rw [add_assoc,e₂,e₁,← add_assoc] at e₃
  exact (add_right_cancel e₃).symm

theorem curveBoxGermIsoAdd (π : G →+ A) (κ : K →+ G) (j : K →+ H)
    (sur : Function.Surjective π) (ker : ∀ x, π x = 0 ↔ ∃ t, κ t = x)
    (e : G → H) (ek : ∀ t, e (κ t) = j t) (et : ∀ x t, e (x+κ t) = e x + j t)
    (eg : ∀ x y, π x ≠ 0 → π y ≠ 0 → π x ≠ π y → π x ≠ -π y →
      e (x+y) = e x + e y) : ∀ x y, e (x+y) = e x + e y := by
  refine curveBoxGermMap π sur e ?_ eg
  intro x y h
  obtain ⟨t,rfl⟩ := (ker y).mp h
  rw [et,ek]

end Q484.JointCrystal
