import Q473Plus.Surface.AdelicCenter
import Q473Plus.Surface.AdelicField

namespace Q473Plus.Surface

theorem surface_field {K L G : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : (L ≃ₐ[K] L) →* G) (cont : Continuous ρ)
    (B Z : Subgroup G) (central : Z ≤ Subgroup.center G)
    (small : B ≤ ρ.range) (op : IsOpen ((B ⊔ Z : Subgroup G) : Set G)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      E.fixingSubgroup.map ρ = (B ⊔ Z) ⊓ ρ.range ∧
      ∀ n, closedLayer (E.fixingSubgroup.map ρ) (n+1) = closedLayer B (n+1) := by
  let U : OpenSubgroup (L ≃ₐ[K] L) := ⟨(B ⊔ Z).comap ρ,op.preimage cont⟩
  let C : ClosedSubgroup (L ≃ₐ[K] L) := ⟨U.toSubgroup,U.isClosed⟩
  let E := IntermediateField.fixedField U.toSubgroup
  have eq : E.fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField C
  have image : E.fixingSubgroup.map ρ = (B ⊔ Z) ⊓ ρ.range := by
    rw [eq]
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x,rfl⟩
    · rintro ⟨hg,x,rfl⟩
      exact ⟨x,hg,rfl⟩
  refine ⟨E,(InfiniteGalois.isOpen_iff_finite E).mp ?_,image,?_⟩
  · rw [eq]
    exact U.isOpen
  · rw [image]
    exact central_closed_layers (le_inf le_sup_left small)
      (inf_le_left.trans (sup_le_sup le_rfl central))

end Q473Plus.Surface
