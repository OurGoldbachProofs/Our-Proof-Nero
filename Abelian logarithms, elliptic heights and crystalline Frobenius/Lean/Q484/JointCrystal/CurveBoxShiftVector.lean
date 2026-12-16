import Q484.JointCrystal.CurveBoxShiftDisjoint
import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 2000000

variable {K A L V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup A] [AddCommGroup L] [AddCommGroup V]
    (W : WeierstrassCurve.Affine K) (π : V →+ W.Point) (b : V → K)
    (T : A →+ V) (l : L →+ V) (hi : Function.Injective (π.comp T))
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • π (l z) = 0 → π (l z) = 0)
    (add : ∀ u v, π u ≠ 0 → π v ≠ 0 →
      affineCoords W (π u) false ≠ affineCoords W (π v) false →
      b (u+v) = b u + b v - curveBoxSlope W (π u) (π v))

include hi ht hl add in
theorem curveBoxShiftVectorAdd (a d : A) (ha : a ≠ 0) (hd : d ≠ 0)
    (ne : a ≠ d) (op : a ≠ -d) (z w : L) :
    b (T (a+d) + l (z+w)) = b (T a + l z) + b (T d + l w) -
      curveBoxSlope W (π (T a) + π (l z)) (π (T d) + π (l w)) := by
  have h {i : A} (hn : i ≠ 0) (u : L) : π (T i) + π (l u) ≠ 0 := curveBoxShiftNonzero (π.comp T) (π.comp l) hi ht hl hn u
  have hp : π (T a + l z) ≠ 0 := by rw [map_add]; exact h ha z
  have hq : π (T d + l w) ≠ 0 := by rw [map_add]; exact h hd w
  have hx : affineCoords W (π (T a + l z)) false ≠ affineCoords W (π (T d + l w)) false := by
    rw [map_add,map_add]
    exact curveBoxShiftCoordinate W (π.comp T) (π.comp l) hi ht hl ha hd ne op z w
  rw [map_add T,map_add l,add_add_add_comm,add _ _ hp hq hx,map_add π,map_add π]

include hi in
theorem curveBoxShiftVectorVertical (vertical : V → K)
    (hv : ∀ u v, π u ≠ 0 → π v = 0 → b (u+v) = b u + vertical v)
    {a : A} (ha : a ≠ 0) {z : L} (hz : π (l z) = 0) :
    b (T a + l z) = b (T a) + vertical (l z) :=
  hv _ _ (fun h => ha (hi (h.trans (map_zero (π.comp T)).symm))) hz

include hi ht hl add in
theorem curveBoxShiftVectorNonvertical {a : A} (ha : a ≠ 0) {z : L} (hz : π (l z) ≠ 0) :
    b (T a + l z) = b (T a) + b (l z) - curveBoxSlope W (π (T a)) (π (l z)) := by
  have hp : π (T a) ≠ 0 := fun h => ha (hi (h.trans (map_zero (π.comp T)).symm))
  have hn (w : L) : π (T a) + π (l w) ≠ 0 :=
    curveBoxShiftNonzero (π.comp T) (π.comp l) hi ht hl ha w
  have ne : π (T a) ≠ π (l z) := by
    intro e
    apply hn (-z)
    rw [map_neg,map_neg,e,add_neg_cancel]
  have op : π (T a) ≠ -π (l z) := by
    intro e
    apply hn z
    rw [e,neg_add_cancel]
  exact add _ _ hp hz (trace_slope_coordinate W _ _ hz hp ne op).symm

end Q484.JointCrystal

