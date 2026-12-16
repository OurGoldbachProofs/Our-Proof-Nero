import Q484.JointCrystal.CurveBoxJetOriginLimit
import Q484.JointCrystal.CurveBoxJetDual
import Q484.JointCrystal.CurveBoxSlopeLine

namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1800000

variable {K : Type*} [Field K]

theorem curveBoxJetOriginChange (b x y : K) :
    (curveBoxJetUnit (-(y/x))).val =
      1 + DualNumber.eps * TrivSqZeroExt.inl (y/x) ∧
    curveBoxJetUnit b * curveBoxJetUnit (-(y/x)) = curveBoxJetUnit (b-y/x) := by
  constructor
  · apply TrivSqZeroExt.ext
    · change (1 : K) = 1+0*(y/x)
      simp
    · change -(-(y/x)) = 0+(0*0+1*(y/x))
      simp
  · rw [curveBoxJetUnit_mul,sub_eq_add_neg]

theorem curveBoxJetOriginZero (a c u v : K) :
    eval 0 (curveBoxJetOriginDen a c u) = 1 ∧
    curveBoxJetUnit (eval 0 (curveBoxJetOriginNum u v) / eval 0 (curveBoxJetOriginDen a c u)) = 1 := by
  obtain ⟨hn,hd⟩ := curveBoxJetOriginEval a c u v
  refine ⟨hd,?_⟩
  rw [hn,zero_div]
  apply Units.ext
  exact TrivSqZeroExt.ext rfl (neg_zero : -(0 : K) = 0)

variable [CharZero K]

theorem curveBoxJetOrigin (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P U : W.Point) (hp : P ≠ 0)
    (hx : affineCoords W P false ≠ 0) (hy : affineCoords W P true ≠ 0)
    (sep : affineCoords W U false ≠ affineCoords W P false)
    (z : Bool → K) (ht : z false = -affineCoords W P false / affineCoords W P true)
    (hw : z true = -1 / affineCoords W P true) :
    let u := affineCoords W U false
    let v := affineCoords W U true
    eval z (curveBoxJetOriginDen W.a₄ W.a₆ u) ≠ 0 ∧
    curveBoxJetUnit (curveBoxSlope W P U) *
      curveBoxJetUnit (-(affineCoords W P true / affineCoords W P false)) =
      curveBoxJetUnit (eval z (curveBoxJetOriginNum u v) /
        eval z (curveBoxJetOriginDen W.a₄ W.a₆ u)) := by
  have eq : (affineCoords W P true)^2 =
      (affineCoords W P false)^3+W.a₄*affineCoords W P false+W.a₆ := by
    linear_combination (curveBoxShortEqn W h₁ h₂ h₃ P hp) / 4
  obtain ⟨dn,e⟩ := curveBoxGermRemainder W.a₄ W.a₆ _ (affineCoords W U true)
    _ _ _ _ eq hx hy sep ht hw
  simp only [curveBoxJetOriginDen,curveBoxJetOriginNum,map_sub,map_one,map_mul,map_neg,
    map_pow,eval_C,eval_X,curveBoxJetUnit_mul,← sub_eq_add_neg,curveBoxSlope_comm W P U]
  exact ⟨dn,congrArg curveBoxJetUnit e⟩

theorem curveBoxJetOriginFrame (a b c m x y : K) (law : c = a+b-m) :
    curveBoxJetUnit (a-y/x) * curveBoxJetUnit b =
      curveBoxJetUnit c * (curveBoxJetUnit m * curveBoxJetUnit (-(y/x))) := by
  rw [curveBoxJetUnit_mul,curveBoxJetUnit_mul m,curveBoxJetUnit_mul,law]
  congr 1
  ring

end Q484.JointCrystal
