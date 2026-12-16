import Q473Plus.PrimaryPlane

namespace Q473Plus

/-- The image of the dual isogeny is the inverse image of the annihilator
of its kernel. The return map tests divisibility before cancellation. -/
theorem pullback_range {p : ℕ} {X Y V : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V]
    (pull : Y →+ X) (back : X →+ Y)
    (comp : ∀ x, pull (back x) = p • x)
    (cancel : ∀ a b : X, p • a = p • b → a = b)
    (kernel : AddSubgroup V) (eval : X → V → ZMod p)
    (vanish : ∀ y v, v ∈ kernel → eval (pull y) v = 0)
    (div : ∀ x, (∀ v ∈ kernel, eval x v = 0) → ∃ y, back x = p • y)
    (x : X) : x ∈ pull.range ↔ ∀ v ∈ kernel, eval x v = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact vanish y
  · intro hz
    obtain ⟨y,hy⟩ := div x hz
    refine ⟨y,cancel _ _ ?_⟩
    rw [← map_nsmul,← hy,comp]

end Q473Plus
