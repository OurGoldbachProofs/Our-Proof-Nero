import Q484.Crystal.TraceRational

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {U : Type*} [Field U] [DecidableEq U] {E : WeierstrassCurve.Affine U}

theorem trace_chord_point (P Q : E.Point) (hp : P ∈ affineOpen E)
    (hq : Q ∈ affineOpen E)
    (hne : affineCoords E P false ≠ affineCoords E Q false) :
    chordEquations E (affineCoords E P false) (affineCoords E P true)
      (affineCoords E Q false) (affineCoords E Q true)
      (affineCoords E (P + Q) false) (affineCoords E (P + Q) true) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hP =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v hQ =>
      obtain ⟨r, s, hR, he, hc⟩ := chord_sum_affine hP hQ (show x ≠ u from hne)
      rw [he]
      exact hc

theorem trace_chord_shift {H : Type*} [Group H] [MulSemiringAction H U]
    (D : Subfield U) {x y : U} (hp : E.Nonsingular x y) (Q : H → E.Point)
    (hq : ∀ a, a ≠ 1 → Q a ∈ affineOpen E)
    (hd : ∀ a, a ≠ 1 → ∀ b, affineCoords E (Q a) b ∈ D)
    (hne : ∀ a, a ≠ 1 → x ≠ affineCoords E (Q a) false)
    (ht : ∀ a, a ≠ 1 → ∀ b : Bool,
      affineCoords E (Point.some x y hp + Q a) b = a • (if b then y else x)) :
    ∀ a : H, a ≠ 1 → ∃ u v, u ∈ D ∧ v ∈ D ∧ x ≠ u ∧
      chordEquations E x y u v (a • x) (a • y) := by
  intro a ha
  refine ⟨_, _, hd a ha false, hd a ha true, hne a ha, ?_⟩
  have hc := trace_chord_point (Point.some x y hp) (Q a)
    (by simp [affineOpen]) (hq a ha) (hne a ha)
  rw [ht a ha false, ht a ha true] at hc
  exact hc

end Q484.Crystal
