import Q484.JointCrystal.CurveBoxMixedTangent

namespace Q484.JointCrystal
open Q484.Crystal Filter WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1800000

private theorem double_slope_secant {x X z Z a g h : K} (hx : X^2 = 4*x^3-g*x-h)
    (hz : Z^2 = 4*z^3-g*z-h) (hne : x ≠ z) (ha : Z-X = 2*a*(z-x)) :
    X*a + a^2*(z-x) = z^2+x*z+x^2-g/4 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
  rw [show Z = X + 2*a*(z-x) by linear_combination ha] at hz
  linear_combination (hz - hx) / 4

private theorem double_slope_pair {x X y Y u U a b c : K}
    (hy : Y-X = 2*b*(y-x)) (hu : U = -X-2*a*(u-x))
    (hc : U-Y = 2*c*(u-y)) :
    (a+c)*(u-y) = -X+(a+b)*(x-y) := by
  linear_combination (hu - hy - hc) / 2

private theorem double_slope_cross {x X y z u v a b c d g : K}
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

private theorem double_slope_off {G : Type*} [AddCommGroup G] (P : G) :
    ∀ᶠ R : G in cofinite, R ≠ 0 ∧ P ≠ R ∧ P ≠ -R := by
  have avoid (a : G) : ∀ᶠ R : G in cofinite, R ≠ a :=
    (Set.finite_singleton a).eventually_cofinite_notMem
  filter_upwards [avoid 0,avoid P,avoid (-P)] with R hr hp hn
  exact ⟨hr,hp.symm,fun e => hn (by rw [e,neg_neg])⟩

private theorem double_slope_shift {G : Type*} [AddCommGroup G] (P Q : G) :
    ∀ᶠ R : G in cofinite, P+R ≠ 0 ∧ Q ≠ P+R ∧ Q ≠ -(P+R) := by
  have inj : Function.Injective (fun R : G => P+R) := fun _ _ h => add_left_cancel h
  exact inj.tendsto_cofinite.eventually (double_slope_off Q)

variable [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
include h₁ h₂ h₃

theorem curveBoxGermDouble (P : W.Point) (hp : P ≠ 0) (neg : P ≠ -P) :
    ∀ᶠ R : W.Point in cofinite, curveBoxSlope W P R + curveBoxSlope W P (P+R) =
      curveBoxTangent W P + curveBoxSlope W (P+P) R := by
  filter_upwards [double_slope_off P,double_slope_shift P P,double_slope_off (P+P)]
    with R hR hS hT
  obtain ⟨hr,pr,nr⟩ := hR
  obtain ⟨hpr,qr,nq⟩ := hS
  obtain ⟨_,sr,ns⟩ := hT
  have hpq : P+P ≠ 0 := fun e => neg (eq_neg_of_add_eq_zero_left e)
  have point := curveBoxShortEqn W h₁ h₂ h₃
  have chord := curveBoxShortChord W h₁ h₂ h₃
  obtain ⟨nz,ha,hu,hU⟩ := chord P R hp hr pr nr
  obtain ⟨ht,hv,hV⟩ := curveBoxTangentData W h₁ h₂ h₃ P hp neg
  obtain ⟨nc,hc,_⟩ := chord P (P+R) hp hpr qr nq
  obtain ⟨nd,hd,_⟩ := chord (P+P) R hpq hr sr ns
  have ea := double_slope_secant (point P hp) (point R hr) nz ha
  have hb : 2*affineCoords W P true - 2*affineCoords W P true =
      2*curveBoxTangent W P*(affineCoords W P false-affineCoords W P false) := by ring
  have ec := double_slope_pair hb hU hc
  have ed := double_slope_pair ha hV (show 2*affineCoords W (P+P) true - 2*affineCoords W R true =
      2*curveBoxSlope W (P+P) R*(affineCoords W (P+P) false - affineCoords W R false) by
    unfold curveBoxSlope
    linear_combination -hd)
  refine double_slope_cross ea ?_ hu hv nc nd ec ed
  linear_combination ht

end Q484.JointCrystal