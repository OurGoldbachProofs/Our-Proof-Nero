import Q484.JointCrystal.CurveBoxSlopeAvoid
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal

variable {K α : Type*} [NormedField K] [DecidableEq K] {l : Filter α}
    (W : WeierstrassCurve.Affine K) (Q : α → W.Point)
    (hx : ∀ᶠ t in l, affineCoords W (Q t) false ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (Q t) false)⁻¹) l (𝓝 0))
    (P U : W.Point) (hp : P ≠ 0) (hu : U ≠ 0)
    (ne : affineCoords W P false ≠ affineCoords W U false)

include hx hqx hp hu ne

theorem curveBoxJetAvoidStrong :
    ∀ᶠ t in l, Q t ≠ 0 ∧ P+U ≠ 0 ∧ U+Q t ≠ 0 ∧
      affineCoords W P false ≠ affineCoords W (Q t) false ∧
      affineCoords W U false ≠ affineCoords W (Q t) false ∧
      affineCoords W P false ≠ affineCoords W (U+Q t) false ∧
      affineCoords W (P+U) false ≠ affineCoords W (Q t) false := by
  have avoid (Z : W.Point) : ∀ᶠ t in l, Q t ≠ Z := by
    filter_upwards [curveBoxSlopeAvoid W Q hx hqx Z] with t h
    exact fun e => h (by rw [e])
  have pu : P+U ≠ 0 := fun h => ne ((trace_slope_coordinate_iff W P U hp hu).mpr
    (.inr (eq_neg_of_add_eq_zero_right h)))
  filter_upwards [avoid 0,avoid (-U),avoid (P-U),avoid (-P-U),
    curveBoxSlopeAvoid W Q hx hqx P,curveBoxSlopeAvoid W Q hx hqx U,
    curveBoxSlopeAvoid W Q hx hqx (P+U)] with t nq nu a b c d e
  have uq : U+Q t ≠ 0 := fun h => nu (eq_neg_of_add_eq_zero_right h)
  refine ⟨nq,pu,uq,c.symm,d.symm,trace_slope_coordinate W P _ hp uq ?_ ?_,e.symm⟩
  · exact fun h => a (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h))
  · exact fun h => b (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h))

theorem curveBoxJetAvoid :
    ∀ᶠ t in l, Q t ≠ 0 ∧
      affineCoords W P false ≠ affineCoords W (Q t) false ∧
      affineCoords W U false ≠ affineCoords W (Q t) false ∧
      affineCoords W P false ≠ affineCoords W (U+Q t) false ∧
      affineCoords W (P+U) false ≠ affineCoords W (Q t) false := by
  filter_upwards [curveBoxJetAvoidStrong W Q hx hqx P U hp hu ne] with t h
  exact ⟨h.1,h.2.2.2⟩

end Q484.JointCrystal
