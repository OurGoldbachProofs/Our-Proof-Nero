import Q484.JointCrystal.CurveBoxShiftDisjoint

namespace Q484.JointCrystal
open Q484.Crystal

variable {K A L : Type*} [Field K] [DecidableEq K] [AddCommGroup A] [AddCommGroup L]
    (W : WeierstrassCurve.Affine K) (T : A →+ W.Point) (l : L →+ W.Point)
    (hi : Function.Injective T)
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)

include hi ht hl in
theorem curveBoxShiftPureCoordinate {a : A} (ha : a ≠ 0) (z q : L) (hq : l q ≠ 0) :
    affineCoords W (T a + l z) false ≠ affineCoords W (l q) false := by
  have hp := curveBoxShiftNonzero T l hi ht hl ha z
  refine (trace_slope_coordinate W _ _ hq hp ?_ ?_).symm
  · intro e
    apply curveBoxShiftNonzero T l hi ht hl ha (z-q)
    rw [map_sub,← add_sub_assoc,e,sub_self]
  · intro e
    apply curveBoxShiftNonzero T l hi ht hl ha (z+q)
    rw [map_add,← add_assoc,e,neg_add_cancel]

include hi ht hl in
theorem curveBoxShiftSeparation {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a ≠ b) (hop : a ≠ -b) (z w q : L) (hq : l q ≠ 0) :
    let P := T a + l z
    let U := T b + l w
    let Q := l q
    P ≠ 0 ∧ U ≠ 0 ∧ Q ≠ 0 ∧
    affineCoords W P false ≠ affineCoords W U false ∧
    affineCoords W P false ≠ affineCoords W Q false ∧
    affineCoords W U false ≠ affineCoords W Q false ∧
    affineCoords W P false ≠ affineCoords W (U+Q) false ∧
    affineCoords W (P+U) false ≠ affineCoords W Q false := by
  intro P U Q
  refine ⟨curveBoxShiftNonzero T l hi ht hl ha z, curveBoxShiftNonzero T l hi ht hl hb w, hq,
    curveBoxShiftCoordinate W T l hi ht hl ha hb hne hop z w,
    curveBoxShiftPureCoordinate W T l hi ht hl ha z q hq,
    curveBoxShiftPureCoordinate W T l hi ht hl hb w q hq, ?_, ?_⟩
  · have he : U + Q = T b + l (w+q) := by rw [map_add]; exact add_assoc _ _ _
    rw [he]
    exact curveBoxShiftCoordinate W T l hi ht hl ha hb hne hop z (w+q)
  · have he : P + U = T (a+b) + l (z+w) := by rw [map_add,map_add]; exact add_add_add_comm _ _ _ _
    rw [he]
    exact curveBoxShiftPureCoordinate W T l hi ht hl
      (show a+b ≠ 0 from fun e => hop (eq_neg_of_add_eq_zero_left e)) (z+w) q hq

end Q484.JointCrystal

