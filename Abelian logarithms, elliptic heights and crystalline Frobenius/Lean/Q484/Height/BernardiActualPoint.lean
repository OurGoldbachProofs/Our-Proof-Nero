import Q484.Height.BernardiCoordinates

namespace Q484.Height
open WeierstrassCurve.Affine
open scoped Classical

variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]

/- Both fibres are formed over the original integral model. -/
noncomputable def bernardiActualPoint :
    (W.map (Int.castRingHom ℚ)).Point →+ (W.map (Int.castRingHom ℚ_[p])).Point :=
  Point.map (W' := W) (IsScalarTower.toAlgHom ℤ ℚ ℚ_[p])

theorem bernardiActualPoint_injective :
    Function.Injective (bernardiActualPoint W p) :=
  Point.map_injective (W' := W) (IsScalarTower.toAlgHom ℤ ℚ ℚ_[p])

theorem bernardiActualPoint_some {x y : ℚ}
    (h : (W.map (Int.castRingHom ℚ)).Nonsingular x y) :
    ∃ h' : (W.map (Int.castRingHom ℚ_[p])).Nonsingular (x : ℚ_[p]) (y : ℚ_[p]),
      bernardiActualPoint W p (Point.some _ _ h) = Point.some _ _ h' := by
  let f := IsScalarTower.toAlgHom ℤ ℚ ℚ_[p]
  have h' := (W.baseChange_nonsingular f.injective x y).mpr h
  have ex (t : ℚ) : f t = (t : ℚ_[p]) := by simp [f]
  rw [ex, ex] at h'
  refine ⟨h', ?_⟩
  change Point.some (f x) (f y) ((W.baseChange_nonsingular f.injective x y).mpr h) =
    Point.some _ _ h'
  rw [Point.some.injEq]
  exact ⟨ex x, ex y⟩

theorem bernardiActualPoint_coordinates (A : (W.map (Int.castRingHom ℚ)).Point)
    (ha : A ≠ 0) :
    ∃ h : (W.map (Int.castRingHom ℚ_[p])).Nonsingular
      (bernardiX A : ℚ_[p]) (bernardiY A : ℚ_[p]),
      bernardiActualPoint W p A = Point.some _ _ h := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y h => exact bernardiActualPoint_some W p h

end Q484.Height
