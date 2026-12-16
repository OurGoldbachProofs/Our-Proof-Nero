import Q484.Curve.ConcretePoints

namespace Q484.Curve
noncomputable section

def descentCurve (K : Type*) [Field K] : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, -1, 0⟩

theorem descentCurveEquation {K : Type*} [Field K] (x y : K) :
    (descentCurve K).Equation x y ↔ y^2 = x^3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [descentCurve, sub_eq_add_neg]

theorem descentCurveDelta (K : Type*) [Field K] : (descentCurve K).Δ = 64 := by
  norm_num [descentCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance descentCurveElliptic (K : Type*) [Field K] [CharZero K] :
    WeierstrassCurve.IsElliptic (descentCurve K) := by
  constructor
  rw [descentCurveDelta, isUnit_iff_ne_zero]
  norm_num

def toDescentPoint (p : DescentOpen) : (descentCurve DescentField).Point :=
  .mk ((descentCurveEquation p.val.1 p.val.2).mpr p.property.1)

def ellipticFirst : (descentCurve DescentField).Point := toDescentPoint descentFirst
def ellipticSecond : (descentCurve DescentField).Point := toDescentPoint descentSecond

def descentXY : (descentCurve DescentField).Point → Option (DescentField × DescentField)
  | .zero => none
  | .some x y _ => some (x,y)

@[simp] theorem descentXY_toPoint (p : DescentOpen) :
    descentXY (toDescentPoint p) = some p.val := rfl

theorem toDescentPoint_injective : Function.Injective toDescentPoint := by
  intro p q h
  exact Subtype.ext (Option.some.inj (congrArg descentXY h))

theorem toDescentPoint_ne_zero (p : DescentOpen) : toDescentPoint p ≠ 0 := by
  intro h
  have e : some p.val = (none : Option (DescentField × DescentField)) := congrArg descentXY h
  cases e

theorem ellipticFirstXY :
    descentXY ellipticFirst = some (descentTheta, 1 / descentTheta) := rfl

theorem ellipticSecondXY :
    descentXY ellipticSecond = some (secondX descentTheta, secondY descentTheta) := rfl

end
end Q484.Curve
