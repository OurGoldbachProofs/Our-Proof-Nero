import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [CharZero K]

theorem curveBoxGermRemainder (a c u v x y t w : K)
    (eq : y^2 = x^3+a*x+c) (hx : x ≠ 0) (hy : y ≠ 0) (sep : u ≠ x)
    (ht : t = -x/y) (hw : w = -1/y) :
    1-a*t*w-c*w^2-u*t^2 ≠ 0 ∧
    (v-y)/(u-x)-y/x = (-u*t-v*t^2)/(1-a*t*w-c*w^2-u*t^2) := by
  subst t w
  have den : 1-a*(-x/y)*(-1/y)-c*(-1/y)^2-u*(-x/y)^2 = x^2*(x-u)/y^2 := by
    field_simp
    linear_combination eq
  rw [den]
  have ne := sub_ne_zero.mpr sep.symm
  refine ⟨div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) ne) (pow_ne_zero _ hy),?_⟩
  rw [← neg_sub x u]
  field_simp
  ring

theorem curveBoxGermTransition {G : Type*} [AddCommGroup G] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (π : G →+ W.Point) (b : G → K)
    (add : ∀ P Q : G, π P ≠ 0 → π Q ≠ 0 →
      affineCoords W (π P) false ≠ affineCoords W (π Q) false →
      b (P+Q) = b P + b Q - curveBoxSlope W (π P) (π Q))
    (P Q : G) (hp : π P ≠ 0) (hq : π Q ≠ 0) (t w : K)
    (hx : affineCoords W (π Q) false ≠ 0) (hy : affineCoords W (π Q) true ≠ 0)
    (sep : affineCoords W (π P) false ≠ affineCoords W (π Q) false)
    (ht : t = -affineCoords W (π Q) false / affineCoords W (π Q) true)
    (hw : w = -1 / affineCoords W (π Q) true) :
    let u := affineCoords W (π P) false
    let v := affineCoords W (π P) true
    1-W.a₄*t*w-W.a₆*w^2-u*t^2 ≠ 0 ∧
      b Q - affineCoords W (π Q) true / affineCoords W (π Q) false =
        b (P+Q) - b P + (-u*t-v*t^2)/(1-W.a₄*t*w-W.a₆*w^2-u*t^2) := by
  have eq : (affineCoords W (π Q) true)^2 =
      (affineCoords W (π Q) false)^3+W.a₄*affineCoords W (π Q) false+W.a₆ := by
    linear_combination (curveBoxShortEqn W h₁ h₂ h₃ (π Q) hq) / 4
  obtain ⟨dn,e⟩ := curveBoxGermRemainder W.a₄ W.a₆ _ (affineCoords W (π P) true)
    _ _ t w eq hx hy sep ht hw
  refine ⟨dn,?_⟩
  rw [add P Q hp hq sep,← e]
  unfold curveBoxSlope
  ring

end Q484.JointCrystal
