import Q484.CrystalFull.LiftGraph

namespace Q484.CrystalFull

/-- A scalar upstairs would reduce to the same scalar downstairs. -/
theorem nonscalar_of_reduction {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (r : G →+ H) (surj : Function.Surjective r)
    (a : AddMonoid.End G) (b : AddMonoid.End H)
    (comm : ∀ x, r (a x) = b (r x))
    (ns : ∀ n : ℤ, ∃ y, b y ≠ n • y) :
    ∀ n : ℤ, ∃ x, a x ≠ n • x := by
  intro n
  obtain ⟨y,hy⟩ := ns n
  obtain ⟨x,rfl⟩ := surj y
  refine ⟨x,fun he => hy ?_⟩
  rw [← comm,he,map_zsmul]

/-- A dense open in the *special* fibre suffices, even when reduction
has infinite fibres. For a given x choose one lift of a good translate. -/
theorem reduction_of_dense_commutation {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Infinite H] (r : G →+ H) (surj : Function.Surjective r)
    (a : AddMonoid.End G) (b : AddMonoid.End H)
    (comm : ∀ᶠ z in Filter.cofinite, ∀ y, r y = z → r (a y) = b z) :
    ∀ x, r (a x) = b (r x) := by
  intro x
  let good := fun z => ∀ y, r y = z → r (a y) = b z
  have shift : ∀ᶠ z in Filter.cofinite, good (r x + z) := by
    change Set.Finite {z : H | ¬ good (r x + z)}
    have fin : Set.Finite {z : H | ¬ good z} := comm
    exact fin.preimage ((show Set.InjOn (fun z => r x + z) Set.univ from
      fun _ _ _ _ h => add_left_cancel h).mono (Set.subset_univ _))
  obtain ⟨z,hz,hxz⟩ := (comm.and shift).exists
  obtain ⟨y,rfl⟩ := surj z
  have e := hxz (x+y) (map_add r x y)
  rw [map_add,map_add,map_add,hz y rfl] at e
  exact add_right_cancel e

end Q484.CrystalFull
