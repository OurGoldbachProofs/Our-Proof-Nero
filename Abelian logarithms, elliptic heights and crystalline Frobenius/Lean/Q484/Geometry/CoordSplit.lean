import Mathlib

namespace Q484.Geometry

/-- Extend by zero outside the selected coordinates. -/
theorem coordSplit {g d : ℕ} (L : Type*) [NontriviallyNormedField L]
    (j : Fin g ↪ Fin d) :
    ∃ i : (Fin g → L) → (Fin d → L),
      Continuous i ∧ i 0 = 0 ∧ ∀ v, i v ∘ j = v := by
  classical
  let i := fun (v : Fin g → L) (k : Fin d) =>
    if h : k ∈ Set.range j then v h.choose else 0
  refine ⟨i, continuous_pi fun k => ?_, ?_, ?_⟩
  · by_cases h : k ∈ Set.range j
    · simpa only [i, dite_eq_left h] using
        (continuous_apply h.choose : Continuous (fun v : Fin g → L => v h.choose))
    · simp only [i, dite_eq_right h]
      exact continuous_const
  · funext k
    simp [i]
  · intro v
    funext k
    have h : j k ∈ Set.range j := ⟨k, rfl⟩
    have he : h.choose = k := j.injective h.choose_spec
    simp only [Function.comp_apply, i, dite_eq_left h, he]

end Q484.Geometry

