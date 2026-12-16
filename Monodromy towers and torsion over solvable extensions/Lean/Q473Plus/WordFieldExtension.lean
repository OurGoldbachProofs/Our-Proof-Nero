import Q473Plus.Exact.RealizationProduct
import Q473Plus.Surface.AdelicField

namespace Q473Plus
open Exact.Words

theorem word_field_extension {I K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {F : I → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (L ≃ₐ[K] L) →* ∀ i, F i) (cont : Continuous ρ) (sur : Function.Surjective ρ)
    (p : I) (U : Subgroup (F p)) (op : IsOpen (U : Set (F p))) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      E.fixingSubgroup.map ((Pi.evalMonoidHom F p).comp ρ) = U ∧
      ∀ l, l ≠ p → E.fixingSubgroup.map ((Pi.evalMonoidHom F l).comp ρ) = ⊤ := by
  classical
  let H : OpenSubgroup (L ≃ₐ[K] L) :=
    ⟨U.comap ((Pi.evalMonoidHom F p).comp ρ),op.preimage ((continuous_apply p).comp cont)⟩
  let C : ClosedSubgroup (L ≃ₐ[K] L) := ⟨H.toSubgroup,H.isClosed⟩
  let E := IntermediateField.fixedField H.toSubgroup
  have eq : E.fixingSubgroup = H.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField C
  refine ⟨E,(InfiniteGalois.isOpen_iff_finite E).mp ?_,?_,?_⟩
  · rw [eq]
    exact H.isOpen
  · rw [eq]
    ext b
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hb
      obtain ⟨g,hg⟩ := sur (Function.update (1 : ∀ i, F i) p b)
      have e : ρ g p = b := by rw [hg];simp
      exact ⟨g,show ρ g p ∈ U from e.symm ▸ hb,e⟩
  · intro l hl
    rw [eq]
    apply top_unique
    intro b _
    obtain ⟨g,hg⟩ := full_away_projection ρ sur p l (Ne.symm hl) U b
    exact ⟨g.val,g.property,hg⟩

end Q473Plus
