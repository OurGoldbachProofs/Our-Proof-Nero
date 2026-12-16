import Q484.JointCrystal.CurveBoxSlopeCocycle
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.JointCrystal
open Q484.Crystal

theorem curveBoxSigmaLie {K L V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup L] [AddCommGroup V]
    (W : WeierstrassCurve.Affine K) (l : L →+ W.Point)
    (b : V → K) (π : V →+ W.Point) (j : L → V) (t : L →+ K) (ζ : L → K)
    (sep : ∀ x y, π x ≠ 0 → π x = π y → b x = b y → x = y)
    (add : ∀ x y, π x ≠ 0 → π y ≠ 0 →
      affineCoords W (π x) false ≠ affineCoords W (π y) false →
      b (x+y) = b x + b y - curveBoxSlope W (π x) (π y))
    (proj : ∀ z, π (j z) = l z)
    (val : ∀ z, l z ≠ 0 → b (j z) = t z - ζ z)
    (z q : L) (hz : l z ≠ 0) (hq : l q ≠ 0)
    (hne : affineCoords W (l z) false ≠ affineCoords W (l q) false)
    (hzeta : ζ (z+q) - ζ q - ζ z = curveBoxSlope W (l z) (l q)) :
    j (z+q) = j z + j q := by
  have hs : l (z+q) ≠ 0 := by
    rw [map_add]
    intro e
    exact hne ((trace_slope_coordinate_iff W _ _ hz hq).mpr
      (.inr (eq_neg_of_add_eq_zero_left (by rwa [add_comm]))))
  apply sep
  · rwa [proj]
  · rw [proj,map_add,map_add,proj,proj]
  · have h := add (j z) (j q) (by rwa [proj]) (by rwa [proj]) (by rwa [proj,proj])
    rw [val _ hs,h,val z hz,val q hq,proj,proj,← hzeta,map_add]
    abel

end Q484.JointCrystal

