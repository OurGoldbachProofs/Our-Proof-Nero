import Q484.Crystal.PartialHom

namespace Q484.Crystal

/-- The two domains cover the whole group. On the translated chart the
formula uses the same rational map and a single, fixed target translation. -/
theorem two_chart_extension {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Infinite G] (U : Set G) (hu : Uᶜ.Finite) (f : G → H) (F : G →+ H)
    (agree : ∀ x ∈ U, F x = f x) :
    ∃ t ∈ U, (∀ x, x ∈ U ∨ x+t ∈ U) ∧
      (∀ x, x+t ∈ U → F x = f (x+t) - f t) ∧
      (∀ x ∈ U, x+t ∈ U → f x = f (x+t) - f t) := by
  have hd := (hu.prod hu).image (fun z : G × G => z.1 - z.2)
  obtain ⟨t,ht⟩ := (hu.union hd).exists_notMem
  have htU : t ∈ U := by
    by_contra h
    exact ht (Or.inl h)
  have eq (x : G) (h : x+t ∈ U) : F x = f (x+t) - f t := by
    rw [← agree _ h,← agree _ htU,map_add,add_sub_cancel_right]
  refine ⟨t,htU,?_,eq,fun x hx h => (agree _ hx).symm.trans (eq x h)⟩
  intro x
  by_cases hx : x ∈ U
  · exact Or.inl hx
  right
  by_contra h
  exact ht (Or.inr ⟨(x+t,x),⟨h,hx⟩,by simp⟩)

end Q484.Crystal
