import Q473Plus.Volume.Filtration

namespace Q473Plus.Volume

variable {ι A : Type} [AddCommGroup A] [Module ℂ A]
    (F : ι → ℕ → Submodule ℂ A)
    {W : ι → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (m : ℕ)
    (restriction : ∀ v j, j < m → F v j →ₗ[ℂ] W v)

/-- Auxiliary twists are generated only for j below m. Keep the final
space constant thereafter, with zero restriction at all later steps. -/
noncomputable def boundedRestriction (v : ι) (j : ℕ) :
    F v (min j m) →ₗ[ℂ] W v :=
  if h : j < m then
    (restriction v j h).comp
      (Submodule.inclusion (show F v (min j m) ≤ F v j by rw [min_eq_left h.le]))
  else 0

theorem boundedRestriction_exact
    (exactness : ∀ v j (hj : j < m) (s : F v j),
      restriction v j hj s = 0 → s.val ∈ F v (j+1))
    (v : ι) (j : ℕ) (s : F v (min j m))
    (hs : boundedRestriction F m restriction v j s = 0) :
    s.val ∈ F v (min (j+1) m) := by
  by_cases h : j < m
  · rw [min_eq_left (show j+1 ≤ m from h)]
    have he : min j m = j := min_eq_left h.le
    have hmem : s.val ∈ F v j := by
      have hle : F v (min j m) ≤ F v j := by rw [he]
      exact hle s.property
    refine exactness v j h ⟨s.val, hmem⟩ ?_
    rw [boundedRestriction, dif_pos h] at hs
    exact hs
  · rw [show min (j+1) m = min j m by omega]
    exact s.property

end Q473Plus.Volume
