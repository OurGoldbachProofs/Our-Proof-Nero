import Q484.Crystal.AffineChart

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {k : Type*} [Field k] {E : WeierstrassCurve.Affine k}

/-- The chord equations for the sum on a long Weierstrass model.
The output ordinate uses the reflected third intersection. -/
def chordEquations (E : WeierstrassCurve.Affine k) (x y u v r s : k) : Prop :=
  (r + E.a₂ + x + u) * (x-u)^2 = (y-v)^2 + E.a₁ * (y-v) * (x-u) ∧
  (s + y + E.a₁ * r + E.a₃) * (x-u) = (y-v) * (x-r)

variable [DecidableEq k]

theorem chord_add_iff {x y u v r s : k}
    (hP : E.Nonsingular x y) (hQ : E.Nonsingular u v) (hR : E.Nonsingular r s)
    (hx : x ≠ u) :
    Point.some x y hP + Point.some u v hQ = Point.some r s hR ↔
      chordEquations E x y u v r s := by
  have hn : ¬ (x = u ∧ y = E.negY u v) := fun h => hx h.1
  have hd := sub_ne_zero.mpr hx
  rw [Point.add_some hn, Point.some.injEq]
  have hs : E.slope x u y v = (y-v)/(x-u) := by
    simp [WeierstrassCurve.Affine.slope, hx]
  rw [hs]
  have hxcoord : E.addX x u ((y-v)/(x-u)) = r ↔
      (r + E.a₂ + x + u) * (x-u)^2 = (y-v)^2 + E.a₁ * (y-v) * (x-u) := by
    unfold addX
    constructor
    · intro h
      rw [← h]
      field_simp
      ring
    · intro h
      field_simp
      linear_combination -h
  unfold chordEquations
  rw [← hxcoord]
  apply and_congr_right
  intro hr
  rw [addY, negAddY, hr, negY]
  constructor
  · intro h
    rw [← h]
    field_simp
    ring
  · intro h
    field_simp
    linear_combination -h

theorem chord_sum_affine {x y u v : k} (hP : E.Nonsingular x y)
    (hQ : E.Nonsingular u v) (hx : x ≠ u) :
    ∃ r s : k, ∃ hR : E.Nonsingular r s,
      Point.some x y hP + Point.some u v hQ = Point.some r s hR ∧
      chordEquations E x y u v r s := by
  have hn : ¬ (x = u ∧ y = E.negY u v) := fun h => hx h.1
  refine ⟨_, _, nonsingular_add hP hQ hn, Point.add_some hn, ?_⟩
  exact (chord_add_iff hP hQ _ hx).mp (Point.add_some hn)

end Q484.Crystal
