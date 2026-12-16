import Q473Plus.TateTransition

namespace Q473Plus

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : ℕ}

noncomputable def quotientTowerEquiv (f : X →+ Y) (u : Y →+ X)
    (uf : ∀ x, u (f x) = p • x) (fu : ∀ y, f (u y) = p • y) :
    quotientTate f p ≃+ quotientTate (0 : Y →+ Y) p where
  toFun a := ⟨fun i => f (a.val (i+1)),by
    refine ⟨a.property.2.2,fun i => ?_,rfl⟩
    change p • f (a.val (i+1+1)) = f (a.val (i+1))
    rw [← map_nsmul,a.property.2.1]⟩
  invFun b := ⟨fun i => u (b.val i),by
    refine ⟨?_,fun i => ?_,?_⟩
    · change u (b.val 0) = 0
      rw [b.property.1,map_zero]
    · change p • u (b.val (i+1)) = u (b.val i)
      rw [← map_nsmul,b.property.2.1]
    · change f (u (b.val 1)) = 0
      rw [fu]
      exact (b.property.2.1 0).trans b.property.1⟩
  left_inv a := Subtype.ext (funext fun i => (uf (a.val (i+1))).trans (a.property.2.1 i))
  right_inv b := Subtype.ext (funext fun i => (fu (b.val (i+1))).trans (b.property.2.1 i))
  map_add' a b := Subtype.ext (funext fun i => map_add f (a.val (i+1)) (b.val (i+1)))

end Q473Plus
