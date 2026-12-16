import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u

theorem trace_chart_range {L B Z : Type u} [Field L] [CommRing B] [CommRing Z]
    {X : Scheme.{u}} (j : Spec (.of Z) ⟶ X) [IsOpenImmersion j]
    (o : Spec (.of B) ⟶ X) (cover : Set.range o ∪ Set.range j = Set.univ)
    (P : Spec (.of L) ⟶ X) :
    Set.range P ⊆ Set.range o ∨ ∃ g : Spec (.of L) ⟶ Spec (.of Z), g ≫ j = P := by
  have h : P default ∈ Set.range o ∪ Set.range j := by rw [cover]; exact Set.mem_univ _
  have point (S : Set X) (hp : P default ∈ S) : Set.range P ⊆ S := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z default]
    exact hp
  rcases h with ho|hj
  · exact Or.inl (point _ ho)
  · have hr := point _ hj
    exact Or.inr ⟨IsOpenImmersion.lift j P hr, IsOpenImmersion.lift_fac j P hr⟩

end Q484.Crystal
