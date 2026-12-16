import Q484.JointCrystal.CurveBoxSectionImage
import Q484.JointCrystal.CurveBoxSlopeAvoid

namespace Q484.JointCrystal
open Q484.Crystal Filter Topology
noncomputable section
set_option maxHeartbeats 2300000

variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}

open Classical in
def curveBoxImageValue (U Q : W.Point) (a : W.CoordinateRing) (T : W.Point) : K :=
  if h : W.Equation (affineCoords W T false) (-(affineCoords W T true)) then
    curveBoxPointEval h a / curveBoxPointEval h (curveBoxSectionTest U Q)
  else 0

theorem curveBoxReadSection (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (U Q : W.Point) (e : CurveBoxSectionIso U Q) :
    ∃ a : W.CoordinateRing, ∀ T : W.Point, T ≠ 0 →
      affineCoords W T false ≠ affineCoords W U false →
      affineCoords W T false ≠ affineCoords W Q false →
      curveBoxSectionAt U Q e T (curveBoxImageValue U Q a T) := by
  obtain ⟨x,hx,a,ha⟩ := curveBoxSectionImage U Q e
  refine ⟨a,?_⟩
  intro T ht hu hq
  have h := curveBoxSlopeNegEquation W h₁ h₃ T ht
  have hn := curveBoxSectionTest_ne U Q T h hu hq
  refine ⟨h,a,curveBoxSectionTest U Q,x,hx,ha,hn,?_⟩
  rw [curveBoxImageValue,dif_pos h,div_mul_cancel₀ _ hn]

theorem curveBoxReadSectionAt {F α : Type*} [NormedField F] [DecidableEq F]
    {E : WeierstrassCurve.Affine F} (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    {l : Filter α} (T : α → E.Point) (ht : ∀ᶠ t in l, T t ≠ 0)
    (hx : ∀ᶠ t in l, affineCoords E (T t) false ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords E (T t) false)⁻¹) l (𝓝 0))
    (N : ℕ) (P U Q : E.Point) (hP : N • P = 0) (hQ : N • Q ≠ 0)
    (hp : P ≠ 0) (hu : U ≠ 0) (ne : P ≠ U) (neg : P ≠ -U)
    (e : CurveBoxSectionIso U Q) :
    ∃ a : E.CoordinateRing, curveBoxSectionAt U Q e P (curveBoxImageValue U Q a P) ∧
      ∀ᶠ t in l, curveBoxSectionAt U Q e (T t) (curveBoxImageValue U Q a (T t)) := by
  obtain ⟨a,ha⟩ := curveBoxReadSection h₁ h₃ U Q e
  have hq : Q ≠ 0 := fun h => hQ (by rw [h,smul_zero])
  have sep := trace_slope_coordinate E P Q hp hq
    (fun h => hQ (h.symm ▸ hP)) (by intro h; apply hQ; rw [h,smul_neg,hP,neg_zero])
  refine ⟨a,ha P hp (trace_slope_coordinate E U P hu hp ne neg).symm sep,?_⟩
  filter_upwards [ht,curveBoxSlopeAvoid E T hx hqx U,curveBoxSlopeAvoid E T hx hqx Q]
    with t nt du dq
  exact ha _ nt du dq

end
end Q484.JointCrystal

