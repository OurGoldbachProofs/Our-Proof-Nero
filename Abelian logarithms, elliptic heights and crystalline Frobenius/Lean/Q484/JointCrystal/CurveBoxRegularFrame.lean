import Q484.JointCrystal.CurveBoxReadSection
import Q484.JointCrystal.CurveBoxRegularLimit

namespace Q484.JointCrystal
open Q484.Crystal Q484.Signed MvPolynomial Filter Topology
open scoped nonZeroDivisors
set_option maxHeartbeats 2200000

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K}

def CurveBoxTestLaw (U Q : W.Point) (e : CurveBoxSectionIso U Q) (c : W.Point → K) : Prop :=
  ∀ T : W.Point, T ≠ 0 → affineCoords W T false ≠ affineCoords W U false →
    affineCoords W T false ≠ affineCoords W Q false →
    ∀ (h : W.Equation (affineCoords W T false) (-(affineCoords W T true)))
      (x : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField))
      (a : W.CoordinateRing),
      (x : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField (curveBoxSectionTest U Q) →
      (e x : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField a →
      curveBoxPointEval h a = c T * curveBoxPointEval h (curveBoxSectionTest U Q)

theorem CurveBoxTestLaw.read (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    {U Q : W.Point} {e : CurveBoxSectionIso U Q} {c : W.Point → K}
    (law : CurveBoxTestLaw U Q e c) (T : W.Point) (ht : T ≠ 0)
    (du : affineCoords W T false ≠ affineCoords W U false)
    (dq : affineCoords W T false ≠ affineCoords W Q false) :
    curveBoxSectionAt U Q e T (c T) := by
  obtain ⟨x,hx,a,ha⟩ := curveBoxSectionImage U Q e
  have h := curveBoxSlopeNegEquation W h₁ h₃ T ht
  exact ⟨h,a,curveBoxSectionTest U Q,x,hx,ha,curveBoxSectionTest_ne U Q T h du dq,
    law T ht du dq h x a hx ha⟩

def CurveBoxRegularFrame (U Q : W.Point) (q : K) (T : K → W.Point) (c : W.Point → K) : Prop :=
  (∃ e : CurveBoxSectionIso U Q, CurveBoxTestLaw U Q e c) ∧
    ∃ f g : MvPolynomial Bool K, eval 0 g ≠ 0 ∧ eval 0 f = eval 0 g ∧
      ∀ᶠ t in 𝓝[≠] (0 : K),
        let s := -2 * affineCoords W (T t) false / (2 * affineCoords W (T t) true)
        let w := -2 * (2 * affineCoords W (T t) true)⁻¹
        q * c (T t) * eval (curveBoxOriginPair s w) g = s * eval (curveBoxOriginPair s w) f

end Q484.JointCrystal
