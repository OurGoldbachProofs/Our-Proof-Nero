import Q484.Curve.PointConclusion
import Q484.Curve.KummerChord

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]

def kummerUnit (x : K) : Kˣ :=
  if hx : x = 0 then -1 else Units.mk0 x hx

private theorem kummerUnit_val (x : K) :
    (kummerUnit x : K) = if x = 0 then -1 else x := by
  by_cases h : x = 0 <;> simp [kummerUnit, h]

private theorem kummerUnit_product (x u w : K)
    (left : x = 0 → u*w = -1) (right : u = 0 → x*w = -1)
    (sum : w = 0 → x*u = -1) (chord : ∃ z, x*u*w = z^2) :
    ∃ z : K, ((kummerUnit x * kummerUnit u * kummerUnit w : Kˣ) : K) = z^2 := by
  simp only [Units.val_mul, kummerUnit_val]
  by_cases hx : x = 0
  · have hu : u ≠ 0 := by intro e; simpa [e] using left hx
    have hw : w ≠ 0 := by intro e; simpa [e] using left hx
    refine ⟨1, ?_⟩
    rw [ite_eq_left hx, ite_eq_right hu, ite_eq_right hw, mul_assoc, left hx]
    ring
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by intro e; simpa [e] using right hu
    refine ⟨1, ?_⟩
    rw [ite_eq_right hx, ite_eq_left hu, ite_eq_right hw, mul_comm x, mul_assoc, right hu]
    ring
  by_cases hw : w = 0
  · refine ⟨1, ?_⟩
    rw [ite_eq_right hx, ite_eq_right hu, ite_eq_left hw, sum hw]
    ring
  rwa [ite_eq_right hx, ite_eq_right hu, ite_eq_right hw]

omit [DecidableEq K] in
theorem unitProjection_square (u : Kˣ) (hs : ∃ z : K, (u : K) = z^2) :
    unitProjection K u = 1 := by
  obtain ⟨z,hz⟩ := hs
  have hn : z ≠ 0 := by intro e; exact u.ne_zero (by rw [hz,e]; ring)
  have he : u = (Units.mk0 z hn)^2 := Units.ext (by simpa using hz)
  rw [he, map_pow, unitClasses_expTwo]

def kummerValue : (descentCurve K).Point → UnitClasses K
  | .zero => 0
  | .some x _ _ => (unitProjection K (kummerUnit x)).toAdd

variable [CharZero K]

def kummerFirst (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    (descentCurve K).Point →+ UnitClasses K where
  toFun := kummerValue
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩)
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · exact (add_zero _).symm
    by_cases he : x = u ∧ y = (descentCurve K).negY u v
    · rw [Point.add_of_Y_eq he.1 he.2]
      change (1 : Multiplicative (UnitClasses K)) =
        unitProjection K (kummerUnit x) * unitProjection K (kummerUnit u)
      rw [he.1, ← sq, unitClasses_expTwo]
    · let w := (descentCurve K).addX x u ((descentCurve K).slope x u y v)
      have hs := kummerUnit_product x u w (kummerChord_left h k he)
        (kummerChord_right h k he) (kummerChord_sum h k he) (kummerChord h k he)
      have eq := unitProjection_square _ hs
      rw [map_mul, map_mul] at eq
      rw [Point.add_some he]
      change unitProjection K (kummerUnit w) =
        unitProjection K (kummerUnit x) * unitProjection K (kummerUnit u)
      have hw := unitClasses_expTwo (unitProjection K (kummerUnit w))
      rw [sq] at hw
      exact mul_right_cancel (hw.trans eq.symm)

theorem kummerFirst_some {x y : K} (h : (descentCurve K).Nonsingular x y) (hx : x ≠ 0) :
    kummerFirst K (.some x y h) = (unitProjection K (Units.mk0 x hx)).toAdd := by
  change (unitProjection K (kummerUnit x)).toAdd = _
  rw [kummerUnit, dite_eq_right hx]

theorem kummerFirst_origin (h : (descentCurve K).Nonsingular 0 0) :
    kummerFirst K (.some 0 0 h) = (unitProjection K (-1)).toAdd := by
  change (unitProjection K (kummerUnit 0)).toAdd = _
  rw [kummerUnit, dite_eq_left rfl]

def kummerFirstModTwo (F : Type*) [Field F] [CharZero F] [DecidableEq F] :
    ModTwo (descentCurve F).Point →ₗ[ZMod 2] UnitClasses F :=
  (QuotientAddGroup.lift (doubles (descentCurve F).Point) (kummerFirst F) (by
    rintro _ ⟨P,rfl⟩
    change kummerFirst F (P + P) = 0
    rw [map_add]
    exact (show Multiplicative.ofAdd (kummerFirst F P) *
      Multiplicative.ofAdd (kummerFirst F P) = 1 by rw [← sq, unitClasses_expTwo])
    )).toZModLinearMap 2

theorem kummerFirstModTwo_mk (P : (descentCurve K).Point) :
    kummerFirstModTwo K (QuotientAddGroup.mk P) = kummerFirst K P := rfl

theorem kummerFirst_open [DecidableEq DescentField] (p : DescentOpen) :
    kummerFirst DescentField (toDescentPoint p) =
      (descentCoordinates (unitProjection DescentField) p).1.toAdd :=
  kummerFirst_some (equation_iff_nonsingular.mp
    ((descentCurveEquation _ _).mpr p.property.1)) p.property.2.1

theorem kummerFirst_independent [DecidableEq DescentField] (a b : ZMod 2)
    (hz : a • kummerFirst DescentField ellipticFirst +
      b • kummerFirst DescentField ellipticSecond = 0) : a = 0 ∧ b = 0 := by
  rw [ellipticFirst, ellipticSecond, kummerFirst_open, kummerFirst_open] at hz
  have e : (a,b) = (0,0) := by
    apply descentFirstSpanInjective
    rw [show ((0,0) : ZMod 2 × ZMod 2) = 0 from rfl, map_zero]
    simp only [pointFirstSpan, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.fst_apply, LinearMap.snd_apply]
    exact hz
  exact Prod.mk.inj e

theorem ellipticPoints_modTwo_independent [DecidableEq DescentField] (a b : ZMod 2)
    (hz : a • (QuotientAddGroup.mk ellipticFirst : ModTwo (descentCurve DescentField).Point) +
      b • QuotientAddGroup.mk ellipticSecond = 0) : a = 0 ∧ b = 0 := by
  have e := congrArg (kummerFirstModTwo DescentField) hz
  rw [map_add, map_smul, map_smul, map_zero, kummerFirstModTwo_mk, kummerFirstModTwo_mk] at e
  exact kummerFirst_independent a b e

end
end Q484.Curve

