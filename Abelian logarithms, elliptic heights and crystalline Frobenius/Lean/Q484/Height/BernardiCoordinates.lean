import Mathlib

namespace Q484.Height
open WeierstrassCurve.Affine

variable {W : WeierstrassCurve.Affine ℚ}

def bernardiX : W.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def bernardiY : W.Point → ℚ
  | .zero => 0
  | .some _ y _ => y

@[simp] theorem bernardiX_zero : bernardiX (0 : W.Point) = 0 := rfl
@[simp] theorem bernardiY_zero : bernardiY (0 : W.Point) = 0 := rfl

theorem bernardi_coordinates {G : Type*} [AddCommGroup G]
    (W : WeierstrassCurve.Affine ℚ) (f : G →+ W.Point) (hf : Function.Injective f)
    (A : G) (ha : A ≠ 0) :
    ∃ h : W.Nonsingular (bernardiX (f A)) (bernardiY (f A)),
      f A = Point.some _ _ h := by
  have hn : f A ≠ 0 := fun e => ha (hf (e.trans (map_zero f).symm))
  cases e : f A with
  | zero => exact (hn e).elim
  | some x y h => exact ⟨h, rfl⟩

end Q484.Height