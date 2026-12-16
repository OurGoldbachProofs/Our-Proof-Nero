import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q484.Projection.Veronese

universe u v

/-- For a closed map it suffices to check closed immersion on opens covering the image. -/
theorem closedImmersion_of_cover_image {X Y : Scheme.{u}} {ι : Type v}
    (f : X ⟶ Y) (hf : IsClosedMap f) (V : ι → Y.Opens)
    (hV : ∀ x : X, ∃ i, f x ∈ V i) (h : ∀ i, IsClosedImmersion (f ∣_ V i)) :
    IsClosedImmersion f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsClosedImmersion)
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨i, hi⟩ := hV x
    exact ⟨V i, hi, h i⟩
  · let U : Y.Opens := ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩
    refine ⟨U, hy, ?_⟩
    haveI : IsEmpty ((f ⁻¹ᵁ U) : Scheme) := by
      refine ⟨fun x => ?_⟩
      have hx : f x.1 ∉ Set.range f := x.2
      exact hx ⟨x.1, rfl⟩
    infer_instance

end Q484.Projection.Veronese
