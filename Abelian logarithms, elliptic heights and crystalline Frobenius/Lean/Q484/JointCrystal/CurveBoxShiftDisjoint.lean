import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.JointCrystal
open Q484.Crystal

variable {A D V : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup V]

theorem curveBoxShiftNonzero (T : A →+ V) (l : D →+ V) (hi : Function.Injective T)
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    {a : A} (ha : a ≠ 0) (z : D) : T a + l z ≠ 0 := by
  intro e
  obtain ⟨n,hn,hna⟩ := ht a
  have hz := congrArg (fun v : V => n • v) e
  simp only [smul_add, ← map_nsmul T, hna, map_zero, zero_add, smul_zero] at hz
  rw [hl z n hn hz,add_zero] at e
  exact ha (hi (e.trans (map_zero T).symm))

theorem curveBoxShiftDisjoint (T : A →+ V) (l : D →+ V) (hi : Function.Injective T)
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) (hop : a ≠ -b) (z w : D) :
    T a + l z ≠ 0 ∧ T b + l w ≠ 0 ∧
      T a + l z ≠ T b + l w ∧ T a + l z ≠ -(T b + l w) := by
  refine ⟨curveBoxShiftNonzero T l hi ht hl ha z,curveBoxShiftNonzero T l hi ht hl hb w,?_,?_⟩
  · intro h
    apply curveBoxShiftNonzero T l hi ht hl (sub_ne_zero.mpr hne) (z-w)
    rw [map_sub,map_sub]
    exact (show T a - T b + (l z - l w) = T a + l z - (T b + l w) by abel).trans
      (sub_eq_zero.mpr h)
  · intro h
    apply curveBoxShiftNonzero T l hi ht hl
      (show a+b ≠ 0 from fun e => hop (eq_neg_of_add_eq_zero_left e)) (z+w)
    rw [map_add,map_add,add_add_add_comm,h,neg_add_cancel]

theorem curveBoxShiftCoordinate {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (T : A →+ W.Point) (l : D →+ W.Point) (hi : Function.Injective T)
    (ht : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) (hop : a ≠ -b) (z w : D) :
    affineCoords W (T a + l z) false ≠ affineCoords W (T b + l w) false := by
  obtain ⟨hp,hq,ne,op⟩ := curveBoxShiftDisjoint T l hi ht hl ha hb hne hop z w
  exact (trace_slope_coordinate W _ _ hq hp ne op).symm

end Q484.JointCrystal

