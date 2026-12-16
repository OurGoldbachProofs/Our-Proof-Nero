import Mathlib

namespace Q484.Tensor

theorem probeSmallRange {A : Type*} {B : Type} (f : A → B) (g : A → ℝ)
    (h : ∀ a b, f a = f b → g a = g b) :
    (⨆ y : Set.range f, g (Classical.choose y.property)) = ⨆ a, g a := by
  have hr : Set.range (fun y : Set.range f => g (Classical.choose y.property)) =
      Set.range g := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Classical.choose y.property, rfl⟩
    · rintro ⟨a, rfl⟩
      let y : Set.range f := ⟨f a, a, rfl⟩
      exact ⟨y, h _ a (Classical.choose_spec y.property)⟩
  exact congrArg sSup hr

end Q484.Tensor
