import Q484.JointCrystal.CurveBoxShortChord

namespace Q484.JointCrystal
open Q484.Crystal
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1800000

private theorem slope_secant {x X z Z a g h : K} (hx : X^2 = 4*x^3-g*x-h)
    (hz : Z^2 = 4*z^3-g*z-h) (hne : x ≠ z) (ha : Z-X = 2*a*(z-x)) :
    X*a + a^2*(z-x) = z^2+x*z+x^2-g/4 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
  rw [show Z = X + 2*a*(z-x) by linear_combination ha] at hz
  linear_combination (hz - hx) / 4

private theorem slope_pair {x X y Y u U a b c : K}
    (hy : Y-X = 2*b*(y-x)) (hu : U = -X-2*a*(u-x))
    (hc : U-Y = 2*c*(u-y)) :
    (a+c)*(u-y) = -X+(a+b)*(x-y) := by
  linear_combination (hu - hy - hc) / 2

private theorem slope_cross {x X y z u v a b c d g : K}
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

noncomputable def curveBoxSlope (W : WeierstrassCurve.Affine K) (P Q : W.Point) : K :=
  (affineCoords W P true - affineCoords W Q true) /
    (affineCoords W P false - affineCoords W Q false)

theorem curveBoxSlopeCocycle [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (N : ℕ) (P Q R : W.Point) (hP : N • P = 0) (hQ : N • Q = 0) (hR : N • R ≠ 0)
    (hp : P ≠ 0) (hq : Q ≠ 0) (ne : P ≠ Q) (neg : P ≠ -Q) :
    curveBoxSlope W P R + curveBoxSlope W Q (P+R) =
      curveBoxSlope W P Q + curveBoxSlope W (P+Q) R := by
  have off {A B : W.Point} (ha : N • A = 0) (hb : N • B ≠ 0) :
      A ≠ B ∧ A ≠ -B := by
    constructor
    · intro e; exact hb (e ▸ ha)
    · intro e; rw [e,smul_neg,neg_eq_zero] at ha; exact hb ha
  have pr : N • (P+R) ≠ 0 := by rwa [smul_add,hP,zero_add]
  have pq : N • (P+Q) = 0 := by rw [smul_add,hP,hQ,zero_add]
  have hr : R ≠ 0 := fun e => hR (by rw [e,smul_zero])
  have hpr : P+R ≠ 0 := fun e => pr (by rw [e,smul_zero])
  have hpq : P+Q ≠ 0 := fun e => neg (eq_neg_of_add_eq_zero_left e)
  have point := curveBoxShortEqn W h₁ h₂ h₃
  have chord := curveBoxShortChord W h₁ h₂ h₃
  obtain ⟨nz,ha,hu,hU⟩ := chord P R hp hr (off hP hR).1 (off hP hR).2
  obtain ⟨ny,hb,hv,hV⟩ := chord P Q hp hq ne neg
  obtain ⟨nc,hc,_⟩ := chord Q (P+R) hq hpr (off hQ pr).1 (off hQ pr).2
  obtain ⟨nd,hd,_⟩ := chord (P+Q) R hpq hr (off pq hR).1 (off pq hR).2
  have ea := slope_secant (point P hp) (point R hr) nz ha
  have eb := slope_secant (point P hp) (point Q hq) ny hb
  have ec := slope_pair hb hU hc
  have ed := slope_pair ha hV (show 2*affineCoords W (P+Q) true - 2*affineCoords W R true =
      2*curveBoxSlope W (P+Q) R*(affineCoords W (P+Q) false - affineCoords W R false) by
    unfold curveBoxSlope
    linear_combination -hd)
  exact slope_cross ea eb hu hv nc nd ec ed

end Q484.JointCrystal
