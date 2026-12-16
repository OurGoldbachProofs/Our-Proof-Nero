import Q473Plus.Cad.GenericPoint
import Q473Plus.Cad.Multisection

namespace Q473Plus.Cad

variable {K L Q Γ : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [Group Q] [Group Γ]

theorem generic_open (E : IntermediateField K L) [FiniteDimensional K E]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    [TopologicalSpace Q] [CompactSpace Q]
    (ρ : (L ≃ₐ[K] L) →* Γ) (surj : Function.Surjective ρ)
    (ev : Q →* Γ) (cont : Continuous ev)
    (lift : E.fixingSubgroup →* Q)
    (commutes : ∀ h : E.fixingSubgroup, ev (lift h) = ρ h) :
    ev.range.index ∣ Module.finrank K E ∧ IsOpen (ev.range : Set Γ) := by
  have eq : Module.finrank K E = E.fixingSubgroup.index :=
    E.finrank_eq_fixingSubgroup_index
  haveI : E.fixingSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (eq ▸ (Module.finrank_pos (R := K) (M := E)).ne')
  rw [eq]
  exact ⟨multisection_index ρ surj ev E.fixingSubgroup lift commutes,
    multisection_open ρ surj ev cont E.fixingSubgroup lift commutes⟩

end Q473Plus.Cad
