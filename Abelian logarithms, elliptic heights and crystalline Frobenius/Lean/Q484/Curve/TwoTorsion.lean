import Q484.Curve.EllipticPoints
import Q484.Curve.LatticeTwo

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K]

def ellipticXY : (descentCurve K).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x,y)

theorem ellipticXY_injective : Function.Injective (ellipticXY (K := K)) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he
  · rfl
  · cases he
  · cases he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (x,y) = some (u,v) from he))
    rfl

theorem ellipticXY_neg (P : (descentCurve K).Point) (x y : K)
    (he : ellipticXY P = some (x,y)) : ellipticXY (-P) = some (x,-y) := by
  cases P with
  | zero => cases he
  | some u v h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (u,v) = some (x,y) from he))
    rw [Point.neg_some]
    simp [ellipticXY, negY, descentCurve]

theorem ellipticXY_curve (P : (descentCurve K).Point) (x y : K)
    (he : ellipticXY P = some (x,y)) : y^2 = x^3 - x := by
  cases P with
  | zero => cases he
  | some u v h =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (u,v) = some (x,y) from he))
    exact (descentCurveEquation _ _).mp h.1

theorem descentTwoTorsion (F : Type*) [Field F] [CharZero F] [DecidableEq F] :
    Nat.card (twiceHom (descentCurve F).Point).ker = 4 := by
  refine cubicTwoTorsion (ellipticXY (K := F)) ellipticXY_injective rfl
    ellipticXY_neg ellipticXY_curve
    (.mk ((descentCurveEquation (0 : F) 0).mpr (by norm_num)))
    (.mk ((descentCurveEquation (1 : F) 0).mpr (by norm_num)))
    (.mk ((descentCurveEquation (-1 : F) 0).mpr (by norm_num))) rfl rfl rfl

theorem descentLocalDimension (F : Type*) [Field F] [CharZero F] [DecidableEq F]
    {d : ℕ} (i : (Fin d → ℤ_[2]) →+ (descentCurve F).Point)
    (hi : Function.Injective i) (hf : i.range.index ≠ 0) :
    Module.finrank (ZMod 2) (ModTwo (descentCurve F).Point) = d + 2 :=
  localTwoDimension i hi hf (descentTwoTorsion F)

end
end Q484.Curve
