import Mathlib

namespace Q484.Height
universe v

variable {O : Type*} [CommRing O] [IsLocalRing O]

theorem local_projective_frame (M : Type*) [AddCommGroup M] [Module O M]
    [Module.Finite O M] [Module.Projective O M] (hr : Module.finrank O M = 1) :
    Nonempty (O ≃ₗ[O] M) := by
  have : Module.Free O M := Module.free_of_flat_of_isLocalRing
  exact ⟨LinearEquiv.ofFinrankEq O M (by rw [CommSemiring.finrank_self,hr])⟩

theorem local_invertible_frame (M : Type*) [AddCommGroup M] [Module O M]
    [Module.Invertible O M] : Nonempty (O ≃ₗ[O] M) := by
  have : Module.Free O M := Module.free_of_flat_of_isLocalRing
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free O M)
  exact ⟨e.symm⟩

variable {D A J : Type*} [AddCommGroup D] [AddCommGroup A]

/-- On a local base, every tuple of lines in a split torus fibre admits
a simultaneous frame. The frame descriptions need only be given fibrewise. -/
theorem split_torus_projection_surjective (projO : D →+ A)
    (frames : ∀ a, ∃ L : J → ModuleCat.{v} O,
      (∀ j, Module.Invertible O (L j)) ∧
      Nonempty ((∀ j, O ≃ₗ[O] L j) ≃ {d // projO d = a})) :
    Function.Surjective projO := by
  intro a
  obtain ⟨L,hL,⟨e⟩⟩ := frames a
  have hf (j : J) : Nonempty (O ≃ₗ[O] L j) := by
    letI := hL j
    exact local_invertible_frame (L j)
  obtain ⟨d,hd⟩ := e (fun j => Classical.choice (hf j))
  exact ⟨d,hd⟩

end Q484.Height

