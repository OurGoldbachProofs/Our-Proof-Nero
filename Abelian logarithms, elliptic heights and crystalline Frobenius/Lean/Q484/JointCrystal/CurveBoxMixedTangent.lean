import Q484.JointCrystal.CurveBoxShiftRigid

namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open Q484.Signed FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 3500000

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K)

def curveBoxTangent (U : W.Point) : K := W.slope (affineCoords W U false)
  (affineCoords W U false) (affineCoords W U true) (affineCoords W U true)

theorem curveBoxTangentData (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (U : W.Point) (hu : U ≠ 0) (neg : U ≠ -U) :
    2 * affineCoords W U true * curveBoxTangent W U = 3*(affineCoords W U false)^2 + W.a₄ ∧
    affineCoords W (U+U) false = (curveBoxTangent W U)^2 - affineCoords W U false - affineCoords W U false ∧
    2 * affineCoords W (U+U) true = -(2 * affineCoords W U true) -
      2 * curveBoxTangent W U * (affineCoords W (U+U) false - affineCoords W U false) := by
  have hne : affineCoords W U true ≠ W.negY (affineCoords W U false) (affineCoords W U true) := by
    cases U with
    | zero => exact (hu rfl).elim
    | some x y h =>
      intro e
      apply neg
      rw [Point.neg_some,Point.some.injEq]
      exact ⟨rfl,e⟩
  obtain ⟨hx,hy⟩ := trace_slope_ball_sum W U U hu hu neg
  unfold curveBoxTangent
  refine ⟨?_,?_,?_⟩
  · have hn := sub_ne_zero.mpr hne
    simp only [negY,h₁,h₃,zero_mul,sub_zero,sub_neg_eq_add,← two_mul] at hn
    have hy0 := (mul_ne_zero_iff.mp hn).2
    rw [slope_of_Y_ne rfl hne]
    simp only [negY,h₁,h₂,h₃,mul_zero,zero_mul,add_zero,sub_zero,sub_neg_eq_add,← two_mul]
    field_simp
  · rw [hx,addX,h₁,h₂]
    ring
  · rw [hy,hx,addY,negAddY,negY,h₁,h₃]
    ring

theorem curveBoxTangentRatio (U : W.Point) (hu : U ≠ 0) (neg : U ≠ -U)
    (c : W.FunctionField)
    (hc : spanSingleton W.CoordinateRing⁰ c *
      (sigmaPointIdeal U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) *
      sigmaPointIdeal U = sigmaPointIdeal (U + U)) :
    ∃ d : K, d ≠ 0 ∧ c * algebraMap W.CoordinateRing W.FunctionField
        (YClass W (linePolynomial (affineCoords W U false) (affineCoords W U true) (curveBoxTangent W U))) =
      algebraMap K W.FunctionField d * algebraMap W.CoordinateRing W.FunctionField
        (XClass W (affineCoords W (U+U) false)) := by
  obtain ⟨hr,_⟩ := trace_slope_ball_sum W U U hu hu neg
  rw [hr]
  cases U with
  | zero => exact (hu rfl).elim
  | some x y h =>
    have hn : ¬(x = x ∧ y = W.negY x y) := by
      intro e
      apply neg
      rw [Point.neg_some,Point.some.injEq]
      exact e
    exact curveBoxRatioConstant h h hn c hc

private theorem mixed_slope_secant {x X z Z a g h : K} (hx : X^2 = 4*x^3-g*x-h)
    (hz : Z^2 = 4*z^3-g*z-h) (hne : x ≠ z) (ha : Z-X = 2*a*(z-x)) :
    X*a + a^2*(z-x) = z^2+x*z+x^2-g/4 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
  rw [show Z = X + 2*a*(z-x) by linear_combination ha] at hz
  linear_combination (hz - hx) / 4

private theorem mixed_slope_pair {x X y Y u U a b c : K}
    (hy : Y-X = 2*b*(y-x)) (hu : U = -X-2*a*(u-x))
    (hc : U-Y = 2*c*(u-y)) :
    (a+c)*(u-y) = -X+(a+b)*(x-y) := by
  linear_combination (hu - hy - hc) / 2

private theorem mixed_slope_cross {x X y z u v a b c d g : K}
    (ha : X*a+a^2*(z-x) = z^2+x*z+x^2-g/4)
    (hb : X*b+b^2*(y-x) = y^2+x*y+x^2-g/4)
    (hu : u = a^2-x-z) (hv : v = b^2-x-y)
    (hne : y ≠ u) (hne' : v ≠ z)
    (hc : (a+c)*(u-y) = -X+(a+b)*(x-y))
    (hd : (b+d)*(v-z) = -X+(b+a)*(x-z)) :
    a+c = b+d := by
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hne'))
  rw [← mul_assoc,hc,mul_left_comm (b+d),hd]
  rw [hu,hv]
  linear_combination (a+b)*(ha-hb)

theorem curveBoxTangentSlope (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (neg : P ≠ -P)
    (xpq : affineCoords W P false ≠ affineCoords W Q false)
    (xqr : affineCoords W Q false ≠ affineCoords W (P+P) false)
    (xsr : affineCoords W (P+Q) false ≠ affineCoords W P false) :
    curveBoxTangent W P + curveBoxSlope W Q (P+P) =
      curveBoxSlope W P Q + curveBoxSlope W (P+Q) P := by
  have hpr : P+P ≠ 0 := fun e => neg (eq_neg_of_add_eq_zero_left e)
  have hpq : P+Q ≠ 0 := fun e => (curveBoxShiftSeparated W hp hq xpq).2 (eq_neg_of_add_eq_zero_left e)
  have point := curveBoxShortEqn W h₁ h₂ h₃
  have chord := curveBoxShortChord W h₁ h₂ h₃
  obtain ⟨ht,hu,hU⟩ := curveBoxTangentData W h₁ h₂ h₃ P hp neg
  obtain ⟨ny,hb,hv,hV⟩ := chord P Q hp hq (curveBoxShiftSeparated W hp hq xpq).1 (curveBoxShiftSeparated W hp hq xpq).2
  obtain ⟨nc,hc,_⟩ := chord Q (P+P) hq hpr (curveBoxShiftSeparated W hq hpr xqr).1 (curveBoxShiftSeparated W hq hpr xqr).2
  obtain ⟨nd,hd,_⟩ := chord (P+Q) P hpq hp (curveBoxShiftSeparated W hpq hp xsr).1 (curveBoxShiftSeparated W hpq hp xsr).2
  have ea : 2 * affineCoords W P true * curveBoxTangent W P + (curveBoxTangent W P)^2 *
      (affineCoords W P false - affineCoords W P false) =
      (affineCoords W P false)^2 + affineCoords W P false * affineCoords W P false +
      (affineCoords W P false)^2 - (-4 * W.a₄)/4 := by linear_combination ht
  have ha : 2*affineCoords W P true - 2*affineCoords W P true =
      2*curveBoxTangent W P*(affineCoords W P false - affineCoords W P false) := by ring
  have eb := mixed_slope_secant (point P hp) (point Q hq) ny hb
  have ec := mixed_slope_pair hb hU hc
  have ed := mixed_slope_pair ha hV (show 2*affineCoords W (P+Q) true - 2*affineCoords W P true =
      2*curveBoxSlope W (P+Q) P*(affineCoords W (P+Q) false - affineCoords W P false) by
    unfold curveBoxSlope
    linear_combination -hd)
  exact mixed_slope_cross ea eb hu hv nc nd ec ed

end
end Q484.JointCrystal

