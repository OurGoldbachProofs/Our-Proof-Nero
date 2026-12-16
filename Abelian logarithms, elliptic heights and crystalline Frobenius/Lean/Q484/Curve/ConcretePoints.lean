import Q484.Curve.Quintic
import Q484.Curve.PointClasses

namespace Q484.Curve

noncomputable section

/-- Affine open of y² = x³ - x where all three descent factors are units. -/
abbrev DescentOpen := {p : DescentField × DescentField //
  p.2 ^ 2 = p.1 ^ 3 - p.1 ∧ p.1 ≠ 0 ∧ p.1 - 1 ≠ 0 ∧ p.1 + 1 ≠ 0}

def descentFirst : DescentOpen :=
  ⟨(descentTheta, 1 / descentTheta), firstPoint descentTheta descentThetaRelation,
    firstFactors descentTheta descentThetaRelation⟩

def descentSecond : DescentOpen :=
  ⟨(secondX descentTheta, secondY descentTheta), secondPoint descentTheta descentThetaRelation,
    secondFactors descentTheta descentThetaRelation⟩

def thetaUnit : DescentFieldˣ :=
  Units.mk0 descentTheta (firstFactors descentTheta descentThetaRelation).1

def thetaMinusOneUnit : DescentFieldˣ :=
  Units.mk0 (descentTheta - 1) (firstFactors descentTheta descentThetaRelation).2.1

variable {G : Type*} [CommGroup G] (q : DescentFieldˣ →* G)

def descentCoordinates (p : DescentOpen) : G × G :=
  affineClasses q p.val.1 p.property.2.1 p.property.2.2.1

theorem descentFirstCoordinates :
    descentCoordinates q descentFirst = (q thetaUnit, q thetaMinusOneUnit) :=
  firstClasses q descentTheta descentThetaRelation

theorem descentSecondCoordinates (expTwo : ∀ g : G, g^2 = 1) :
    descentCoordinates q descentSecond =
      (q thetaMinusOneUnit, q thetaUnit * q thetaMinusOneUnit) :=
  secondClasses q expTwo descentTheta descentThetaRelation

theorem descentFirstProjection [Module (ZMod 2) (Additive G)]
    (expTwo : ∀ g : G, g^2 = 1)
    (kerSq : ∀ u : DescentFieldˣ, q u = 1 → IsSquare (u : DescentField))
    (coord : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] Additive G)
    (he : coord (1,0) = Additive.ofMul (descentCoordinates q descentFirst).1)
    (hf : coord (0,1) = Additive.ofMul (descentCoordinates q descentSecond).1)
    (a b : ZMod 2) (hz : coord (a,b) = 0) :
    IsSquare (descentTheta ^ a.val * (descentTheta - 1) ^ b.val) := by
  rw [descentFirstCoordinates] at he
  rw [descentSecondCoordinates q expTwo] at hf
  exact firstCoordSquare q kerSq descentTheta descentThetaRelation coord he hf a b hz

end
end Q484.Curve
