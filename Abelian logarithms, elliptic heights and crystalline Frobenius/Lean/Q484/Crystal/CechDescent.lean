import Mathlib

namespace Q484.Crystal

/-- The vertical differential includes the totalization sign. -/
structure CechDouble (R : Type*) [CommRing R] (V : ℕ → ℕ → Type*)
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)] where
  h : ∀ i j, V i j →ₗ[R] V (i+1) j
  v : ∀ i j, V i j →ₗ[R] V i (j+1)
  hh : ∀ i j x, h (i+1) j (h i j x) = 0
  vv : ∀ i j x, v i (j+1) (v i j x) = 0
  anti : ∀ i j x, v (i+1) j (h i j x) + h i (j+1) (v i j x) = 0

namespace CechDouble
variable {R : Type*} [CommRing R] {V : ℕ → ℕ → Type*}
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  (T : CechDouble R V)

theorem totalExactZero
    (inj : ∀ x, T.v 0 0 x = 0 → x = 0)
    (x : V 0 0) (hx : T.v 0 0 x = 0) : x = 0 :=
  inj x hx

/-- Subtract the horizontal component of a vertical primitive. -/
theorem residualClosed (i j : ℕ) (x : V i j) (y : V (i+1) j)
    (hy : T.v (i+1) j y + T.h i (j+1) (T.v i j x) = 0) :
    T.v (i+1) j (y - T.h i j x) = 0 := by
  rw [map_sub, sub_eq_zero]
  exact add_right_cancel (hy.trans (T.anti i j x).symm)

theorem totalExactOne
    (lift : ∀ z, T.v 0 1 z = 0 → ∃ x, T.v 0 0 x = z)
    (inj : ∀ y, T.v 1 0 y = 0 → y = 0)
    (y : V 1 0) (z : V 0 1)
    (hy : T.v 1 0 y + T.h 0 1 z = 0) (hz : T.v 0 1 z = 0) :
    ∃ x, T.h 0 0 x = y ∧ T.v 0 0 x = z := by
  obtain ⟨x,rfl⟩ := lift z hz
  exact ⟨x, (sub_eq_zero.mp (inj _ (T.residualClosed 0 0 x y hy))).symm, rfl⟩

/-- Only exactness on the degree-two diagonal is used. The purely
horizontal equation is unnecessary because v is injective at the bottom. -/
theorem totalExactTwo
    (lift₀ : ∀ z, T.v 0 2 z = 0 → ∃ b, T.v 0 1 b = z)
    (lift₁ : ∀ y, T.v 1 1 y = 0 → ∃ a, T.v 1 0 a = y)
    (inj : ∀ x, T.v 2 0 x = 0 → x = 0)
    (x : V 2 0) (y : V 1 1) (z : V 0 2)
    (hx : T.v 2 0 x + T.h 1 1 y = 0)
    (hy : T.v 1 1 y + T.h 0 2 z = 0) (hz : T.v 0 2 z = 0) :
    ∃ a b, T.h 1 0 a = x ∧ T.v 1 0 a + T.h 0 1 b = y ∧ T.v 0 1 b = z := by
  obtain ⟨b,rfl⟩ := lift₀ z hz
  obtain ⟨a,ha⟩ := lift₁ _ (T.residualClosed 0 1 b y hy)
  have h : T.v 2 0 x + T.h 1 1 (T.v 1 0 a) = 0 := by
    rw [ha, map_sub, T.hh 0 1 b, sub_zero, hx]
  exact ⟨a,b,(sub_eq_zero.mp (inj _ (T.residualClosed 1 0 a x h))).symm,
    by rw [ha, sub_add_cancel], rfl⟩

end CechDouble
end Q484.Crystal
