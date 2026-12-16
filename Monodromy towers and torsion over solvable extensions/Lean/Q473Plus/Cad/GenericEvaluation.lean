import Q473Plus.Cad.GenericOpen

namespace Q473Plus.Cad

theorem generic_evaluation {R K A L Q Γ : Type} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [Nontrivial (TensorProduct R K A)] [Field L] [Algebra K L] [IsAlgClosed L]
    [IsGalois K L] [Group Q] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [TopologicalSpace Q] [CompactSpace Q]
    (ρ : (L ≃ₐ[K] L) →* Γ) (surj : Function.Surjective ρ)
    (ev : Q →* Γ) (cont : Continuous ev)
    (functorial : ∀ (E : IntermediateField K L) [FiniteDimensional K E]
      (q : A →+* E), (∀ r, q (algebraMap R A r) = algebraMap K E (algebraMap R K r)) →
      ∃ lift : E.fixingSubgroup →* Q, ∀ h : E.fixingSubgroup, ev (lift h) = ρ h) :
    IsOpen (ev.range : Set Γ) := by
  obtain ⟨E,f,a,fin,sep,q,hq⟩ := generic_multisection R K A
  let i : E →ₐ[K] L := IsAlgClosed.lift
  haveI : FiniteDimensional K i.fieldRange := Module.Finite.of_surjective
    i.equivFieldRange.toLinearMap i.equivFieldRange.surjective
  obtain ⟨lift,h⟩ := functorial i.fieldRange (i.equivFieldRange.toRingEquiv.toRingHom.comp q)
    (fun r => by
      change i.equivFieldRange (q (algebraMap R A r)) = _
      rw [hq, i.equivFieldRange.commutes])
  exact (generic_open i.fieldRange ρ surj ev cont lift h).2

end Q473Plus.Cad
