import Mathlib

namespace Q484.Curve

theorem transferIndex {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (e : Y ≃+ Z) (f : X →+ Y) (hf : Function.Injective f) (h : f.range.index ≠ 0) :
    ∃ g : X →+ Z, Function.Injective g ∧ g.range.index ≠ 0 := by
  refine ⟨e.toAddMonoidHom.comp f, e.injective.comp hf, ?_⟩
  have hr : (e.toAddMonoidHom.comp f).range = f.range.map e.toAddMonoidHom := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  rw [hr]
  exact ne_of_eq_of_ne (f.range.index_map_equiv e) h

end Q484.Curve

