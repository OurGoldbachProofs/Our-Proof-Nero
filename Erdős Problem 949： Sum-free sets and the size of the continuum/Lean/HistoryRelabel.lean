import HistoryFresh

namespace E949.Restriction.Padding
open E949.Ranked
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : State α}
    {f : X.data.coord → Y.data.coord}
    {send : (X.data.coord → ℚ) → (Y.data.coord → ℚ)}

theorem Extension.reverse (e : Extension X Y f send) (allY : Y.live = Set.univ) :
    ∃ g back, Extension Y X g back ∧ Function.LeftInverse g f ∧
      Function.LeftInverse back send := by
  have onto : Function.Surjective f := by
    intro y
    have mem : y ∈ Y.live := by rw [allY]; exact Set.mem_univ y
    rw [e.range_eq] at mem
    exact mem
  let g := (Equiv.ofBijective f ⟨e.injective,onto⟩).symm
  have gf : ∀ x, g (f x) = x := (Equiv.ofBijective f ⟨e.injective,onto⟩).symm_apply_apply
  have fg : ∀ y, f (g y) = y := (Equiv.ofBijective f ⟨e.injective,onto⟩).apply_symm_apply
  have gi : Function.Injective g := g.injective
  refine ⟨g,pull f,?_,gf,e.labels.retract⟩
  refine ⟨allY,gi,?_,?_,?_,?_⟩
  · constructor
    · intro v j
      exact congrArg v (fg j)
    · intro _ i outside
      exact False.elim (outside ⟨f i,gf i⟩)
  · constructor
    · intro i _ j _
      have ord := e.branch.order (g i) (e.every _) (g j) (e.every _)
      rw [fg,fg] at ord
      exact ord.symm
    · intro i _ D _
      have cmp := e.branch.comparison (g i) (e.every _) (D.image g)
        (fun j _ => e.every j)
      have imgs : (D.image g).image f = D := by
        ext j
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
          rwa [fg]
        · intro hj
          exact ⟨g j,⟨j,hj,rfl⟩,fg j⟩
      rw [imgs,fg] at cmp
      exact cmp.symm
    · intro i _ j _ ne k _
      have close := e.branch.closure (g i) (e.every _) (g j) (e.every _)
        (fun eq => ne (gi eq)) (g k) (e.every _)
      rw [fg,fg,fg] at close
      exact close.symm
  · rw [e.allLive,allY,Set.image_univ,Set.range_eq_univ.mpr g.surjective]
  · rw [e.spec]
    ext x
    constructor
    · intro hx
      exact ⟨send x,⟨x,hx,rfl⟩,e.labels.retract x⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      rwa [e.labels.retract]

/-- Under a bijective relabelling, preservation of the finite comparison
table suffices. There is no equality assumption on ordinal heights or ranks. -/
theorem Extension.condition_iff_of_full (e : Extension X Y f send)
    (allY : Y.live = Set.univ) : Condition Move Good X ↔ Condition Move Good Y := by
  obtain ⟨_,_,back,_,_⟩ := e.reverse allY
  exact ⟨e.condition,back.condition⟩

#print axioms Extension.condition_iff_of_full
end E949.Restriction.Padding
