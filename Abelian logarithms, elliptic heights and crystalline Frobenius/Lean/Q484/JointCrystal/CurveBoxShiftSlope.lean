import Q484.JointCrystal.CurveBoxSlopeLine

namespace Q484.JointCrystal
open Q484.Crystal
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1800000

private theorem shift_slope_secant {x X z Z a g h : K} (hx : X^2 = 4*x^3-g*x-h)
    (hz : Z^2 = 4*z^3-g*z-h) (hne : x ≠ z) (ha : Z-X = 2*a*(z-x)) :
    X*a + a^2*(z-x) = z^2+x*z+x^2-g/4 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
  rw [show Z = X + 2*a*(z-x) by linear_combination ha] at hz
  linear_combination (hz - hx) / 4

private theorem shift_slope_pair {x X y Y u U a b c : K}
    (hy : Y-X = 2*b*(y-x)) (hu : U = -X-2*a*(u-x))
    (hc : U-Y = 2*c*(u-y)) :
    (a+c)*(u-y) = -X+(a+b)*(x-y) := by
  linear_combination (hu - hy - hc) / 2

private theorem shift_slope_cross {x X y z u v a b c d g : K}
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

theorem curveBoxShiftSeparated (W : WeierstrassCurve.Affine K)
    {A B : W.Point} (ha : A ≠ 0) (hb : B ≠ 0)
    (sep : affineCoords W A false ≠ affineCoords W B false) : A ≠ B ∧ A ≠ -B := by
  have h := (trace_slope_coordinate_iff W B A hb ha).mpr
  exact ⟨fun e => sep (h (.inl e)).symm,fun e => sep (h (.inr e)).symm⟩

theorem curveBoxShiftSlope [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P Q R : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0) (hr : R ≠ 0)
    (xpq : affineCoords W P false ≠ affineCoords W Q false)
    (xpr : affineCoords W P false ≠ affineCoords W R false)
    (xqr : affineCoords W Q false ≠ affineCoords W (P+R) false)
    (xsr : affineCoords W (P+Q) false ≠ affineCoords W R false) :
    curveBoxSlope W P R + curveBoxSlope W Q (P+R) =
      curveBoxSlope W P Q + curveBoxSlope W (P+Q) R := by

  have hpr : P+R ≠ 0 := fun e => (curveBoxShiftSeparated W hp hr xpr).2 (eq_neg_of_add_eq_zero_left e)
  have hpq : P+Q ≠ 0 := fun e => (curveBoxShiftSeparated W hp hq xpq).2 (eq_neg_of_add_eq_zero_left e)
  have point := curveBoxShortEqn W h₁ h₂ h₃
  have chord := curveBoxShortChord W h₁ h₂ h₃
  obtain ⟨nz,ha,hu,hU⟩ := chord P R hp hr (curveBoxShiftSeparated W hp hr xpr).1 (curveBoxShiftSeparated W hp hr xpr).2
  obtain ⟨ny,hb,hv,hV⟩ := chord P Q hp hq (curveBoxShiftSeparated W hp hq xpq).1 (curveBoxShiftSeparated W hp hq xpq).2
  obtain ⟨nc,hc,_⟩ := chord Q (P+R) hq hpr (curveBoxShiftSeparated W hq hpr xqr).1 (curveBoxShiftSeparated W hq hpr xqr).2
  obtain ⟨nd,hd,_⟩ := chord (P+Q) R hpq hr (curveBoxShiftSeparated W hpq hr xsr).1 (curveBoxShiftSeparated W hpq hr xsr).2
  have ea := shift_slope_secant (point P hp) (point R hr) nz ha
  have eb := shift_slope_secant (point P hp) (point Q hq) ny hb
  have ec := shift_slope_pair hb hU hc
  have ed := shift_slope_pair ha hV (show 2*affineCoords W (P+Q) true - 2*affineCoords W R true =
      2*curveBoxSlope W (P+Q) R*(affineCoords W (P+Q) false - affineCoords W R false) by
    unfold curveBoxSlope
    linear_combination -hd)
  exact shift_slope_cross ea eb hu hv nc nd ec ed

end Q484.JointCrystal
