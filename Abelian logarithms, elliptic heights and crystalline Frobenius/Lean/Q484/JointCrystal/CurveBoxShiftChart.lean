import Mathlib

namespace Q484.JointCrystal

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

theorem curveBoxShiftChart (A B C : D → G)
    (h : ∀ z w, A z + B w = C (z+w)) :
    ∃ e : D →+ G, ∀ z, A z = A 0 + e z ∧ B z = B 0 + e z ∧ C z = C 0 + e z := by
  have ha (z : D) : A z + B 0 = C z := by simpa using h z 0
  have hb (z : D) : A 0 + B z = C z := by simpa using h 0 z
  let e : D →+ G :=
    { toFun := fun z => C z - C 0
      map_zero' := sub_self _
      map_add' := by
        intro z w
        rw [← h z w,← ha z,← hb w,← ha 0]
        abel }
  refine ⟨e,fun z => ?_⟩
  change A z = A 0 + (C z - C 0) ∧ B z = B 0 + (C z - C 0) ∧ C z = C 0 + (C z - C 0)
  refine ⟨?_,?_,by abel⟩
  · rw [← ha z,← ha 0]
    abel
  · rw [← hb z,← hb 0]
    abel

theorem curveBoxShiftChartTransfer (e : D →+ G) (A T C : D → G)
    (ha : ∀ z, A z = A 0 + e z)
    (h : ∀ z w, A z + T w = C (z+w)) :
    ∀ z, T z = T 0 + e z := by
  intro z
  have eq : A 0 + T z = A z + T 0 := by rw [h,h,zero_add,add_zero]
  rw [ha z] at eq
  exact add_left_cancel (show A 0 + T z = A 0 + (T 0 + e z) from eq.trans (by abel))

theorem curveBoxShiftChartTransferLeft (e : D →+ G) (A T C : D → G)
    (ha : ∀ z, A z = A 0 + e z)
    (h : ∀ z w, T z + A w = C (z+w)) :
    ∀ z, T z = T 0 + e z :=
  curveBoxShiftChartTransfer e A T C ha (fun z w => by rw [add_comm,h,add_comm w z])

end Q484.JointCrystal

