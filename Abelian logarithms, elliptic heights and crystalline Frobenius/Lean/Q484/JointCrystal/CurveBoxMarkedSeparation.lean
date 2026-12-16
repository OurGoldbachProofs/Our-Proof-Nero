import Q484.JointCrystal.CurveBoxShiftSeparation

namespace Q484.JointCrystal
open Q484.Crystal

theorem curveBoxMarkedSeparation {K A L : Type*} [Field K] [DecidableEq K]
    [AddCommGroup A] [AddCommGroup L]
    (W : WeierstrassCurve.Affine K) (T : A →+ W.Point) (l : L →+ W.Point)
    (hi : Function.Injective T)
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    {a : A} (ha : a ≠ 0) (z q : L) (hn : l z ≠ 0) (hq : l q ≠ 0) (uq : l z ≠ -l q) :
    let P := T a
    let U := l z
    let Q := l q
    P ≠ 0 ∧
    affineCoords W P false ≠ affineCoords W U false ∧
    affineCoords W P false ≠ affineCoords W Q false ∧
    affineCoords W P false ≠ affineCoords W (U+Q) false ∧
    affineCoords W (P+U) false ≠ affineCoords W Q false ∧
    P ≠ U ∧ P ≠ -U := by
  intro P U Q
  have hp : T a ≠ 0 := fun e => ha (hi (e.trans (map_zero T).symm))
  have avoid (w : L) (hw : l w ≠ 0) :
      affineCoords W (T a) false ≠ affineCoords W (l w) false := by
    simpa only [map_zero,add_zero] using curveBoxShiftPureCoordinate W T l hi ht hl ha 0 w hw
  have hs : l (z+q) ≠ 0 := by
    rw [map_add]
    exact fun e => uq (eq_neg_of_add_eq_zero_left e)
  have pu := avoid z hn
  have h := (trace_slope_coordinate_iff W _ _ hn hp).mpr
  exact ⟨hp,pu,avoid q hq,by simpa only [map_add] using avoid (z+q) hs,
    curveBoxShiftPureCoordinate W T l hi ht hl ha z q hq,
    fun e => pu (h (.inl e)).symm,fun e => pu (h (.inr e)).symm⟩

end Q484.JointCrystal
