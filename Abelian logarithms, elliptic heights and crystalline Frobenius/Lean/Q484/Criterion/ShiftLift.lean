import Q484.Criterion.LocalData

namespace Q484.Criterion

open NumberField Q484.Spectral

variable {F : Type} [Field F] [NumberField F]

/-- At the finite places one can replace a chosen scalar by any element
in its common congruence class. This allows the archimedean selector
to act without changing the previously chosen interpolation weights. -/
theorem choose_shifted_lift {V : Type*} (q : ℕ)
    (R : V → Subring F) (D : ∀ v, Submodule (R v) F)
    (target : V → F) (x : F)
    (hx : ∀ v, localMultiple (2 ^ q) (D v : Set F) (target v - x))
    (Λ : AddSubgroup F)
    (hΛ : ∀ u ∈ Λ, ∀ v, localMultiple (2 ^ q) (D v : Set F) u)
    (r : (F →+* ℂ) → ℝ)
    (select : ∀ a : F, ∃ y : F, y - a ∈ Λ ∧ ∀ σ : F →+* ℂ, ‖σ y‖ ≤ r σ) :
    ∃ y : F, (∀ v, localMultiple (2 ^ q) (D v : Set F) (target v - y)) ∧
      ∀ σ : F →+* ℂ, ‖σ y‖ ≤ r σ := by
  obtain ⟨y, hy, hr⟩ := select x
  refine ⟨y, ?_, hr⟩
  intro v
  obtain ⟨a, ha, hea⟩ := hx v
  obtain ⟨b, hb, heb⟩ := hΛ _ hy v
  exact ⟨a - b, (D v).sub_mem ha hb, by rw [mul_sub, ← hea, ← heb]; abel⟩

end Q484.Criterion
