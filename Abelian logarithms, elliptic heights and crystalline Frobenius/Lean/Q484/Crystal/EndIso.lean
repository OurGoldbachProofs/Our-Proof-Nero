import Mathlib

namespace Q484.Crystal

open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℚ C]

/-- Transport of rational endomorphisms by an isomorphism of objects. -/
noncomputable def endIso {X Y : C} (e : X ≅ Y) : End X ≃ₐ[ℚ] End Y :=
  RingEquiv.toRatAlgEquiv
    { e.conj with
      map_add' := by
        intro f g
        apply End.homEquiv.injective
        change e.inv ≫ (f.asHom + g.asHom) ≫ e.hom =
          (e.inv ≫ f.asHom ≫ e.hom) + (e.inv ≫ g.asHom ≫ e.hom)
        rw [Preadditive.add_comp, Preadditive.comp_add] }

/-- Interface for the iso argument of branches_from_relative_endomorphisms. -/
theorem endIso_of_equal_j {ι k : Type*} (X : ι → C) (j : ι → k)
    (h : ∀ t u, j t = j u → Nonempty (X t ≅ X u)) :
    ∀ t u, j t = j u → Nonempty (End (X t) ≃ₐ[ℚ] End (X u)) := by
  intro t u htu
  obtain ⟨e⟩ := h t u htu
  exact ⟨endIso e⟩

end Q484.Crystal

