import Mathlib

namespace Q484.Tensor

-- Appendix A, lines 5057–5065. E models the integral points of the
-- comparison space. Reduction into the finite ambient group G is f.
variable {E G : Type*} [AddCommGroup E] [AddCommGroup G]

theorem sublatticeIndexDvd (f : E →+ G) (T : AddSubgroup E) (S : AddSubgroup G) :
    (S ⊔ T.map f).index ∣ S.index :=
  AddSubgroup.index_dvd_of_le le_sup_left

theorem sublatticeIndexBound (f : E →+ G) (T : AddSubgroup E) (S : AddSubgroup G)
    {m : ℕ} (hm : 0 < m) (hs : S.index = m) :
    (S ⊔ T.map f).index ≤ m :=
  Nat.le_of_dvd hm (hs ▸ sublatticeIndexDvd f T S)

theorem sublatticeIndexOneDvd (f : E →+ G) (T : AddSubgroup E) (S : AddSubgroup G)
    (h : (S ⊔ f.range).index = 1) :
    (S ⊔ T.map f).index ∣ T.index := by
  have htop : f.range ⊔ (S ⊔ T.map f) = ⊤ := by
    rw [sup_comm, sup_assoc, sup_of_le_right (T.map_le_range f)]
    exact AddSubgroup.index_eq_one.mp h
  have hle : T ≤ (S ⊔ T.map f).comap f := by
    intro x hx
    change f x ∈ S ⊔ T.map f
    exact (show T.map f ≤ S ⊔ T.map f from le_sup_right) ⟨x, hx, rfl⟩
  have hd := AddSubgroup.index_dvd_of_le hle
  rw [AddSubgroup.index_comap] at hd
  have he := congrArg (fun U => (S ⊔ T.map f).relIndex U) htop
  simp only [AddSubgroup.relIndex_sup_right, AddSubgroup.relIndex_top_right] at he
  exact he ▸ hd

theorem sublatticeIndexOneBound (f : E →+ G) (T : AddSubgroup E) (S : AddSubgroup G)
    (h : (S ⊔ f.range).index = 1) (ht : 0 < T.index) :
    (S ⊔ T.map f).index ≤ T.index :=
  Nat.le_of_dvd ht (sublatticeIndexOneDvd f T S h)

end Q484.Tensor
