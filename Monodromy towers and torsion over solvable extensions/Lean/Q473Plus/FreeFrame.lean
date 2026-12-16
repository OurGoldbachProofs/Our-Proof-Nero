import Mathlib

namespace Q473Plus
open IntermediateField
variable {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E]

theorem separating_element [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ a : L, Function.Injective (fun f : L →ₐ[K] E => f a) := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K L
  refine ⟨a, ?_⟩
  intro f g eq
  change f a = g a at eq
  ext x
  have hx : x ∈ IntermediateField.adjoin K ({a} : Set L) := by rw [ha]; trivial
  apply IntermediateField.adjoin_induction K (motive := fun z _ => f z = g z) _ _ _ _ _ hx
  · rintro y (rfl : y = a)
    exact eq
  · intro y
    rw [f.commutes, g.commutes]
  · intro x y _ _ h k
    rw [map_add, map_add, h, k]
  · intro x _ h
    rw [map_inv₀, map_inv₀, h]
  · intro x y _ _ h k
    rw [map_mul, map_mul, h, k]

variable {F Γ : Type*} [Group F] [Group Γ]

/-- Functions on the marking torsor with pairwise distinct coordinates
give points of the free locus in the regular representation. -/
theorem free_frame [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (mark : F → L →ₐ[K] E) (inj : Function.Injective mark)
    (ρ : Γ →* F) (τ : Γ →* (E ≃ₐ[K] E))
    (descent : ∀ γ x y, mark (ρ γ * x) y = τ γ (mark x y)) :
    ∃ v : F → E, (∀ γ x, v (ρ γ * x) = τ γ (v x)) ∧
      ∀ u : F, (∀ x, v (x * u) = v x) → u = 1 := by
  obtain ⟨a,ha⟩ := separating_element (K := K) (L := L) (E := E)
  refine ⟨fun x => mark x a, fun γ x => descent γ x a, ?_⟩
  intro u hu
  simpa using inj (ha (hu 1))

end Q473Plus
