import Q473Plus.Cad.GenericEvaluation

namespace Q473Plus.Cad.StalkAction

theorem evaluation_block {R K A L G Γ ι k Ω : Type} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [Nontrivial (TensorProduct R K A)] [Field L] [Algebra K L] [IsAlgClosed L]
    [IsGalois K L] [Group G] [Group Γ] [MulAction G ι] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Field k] [Field Ω] [Algebra k Ω]
    (ρ : (L ≃ₐ[K] L) →* Γ) (surj : Function.Surjective ρ)
    (B : StalkAction G Γ ι) (F : IntermediateField k Ω) (σ : (Ω ≃ₐ[k] Ω) →* G)
    (τ : (Ω ≃ₐ[F] Ω) →* Γ) (e : (F →ₐ[k] Ω) ≃ ι)
    (equivariance : ∀ g : Ω ≃ₐ[k] Ω, e (g.toAlgHom.comp F.val) = σ g • e F.val)
    (comparison : ∀ g : Ω ≃ₐ[F] Ω, B.act (σ (g.restrictScalars k)) (e F.val) = τ g)
    (hc : IsClosed (τ.range : Set Γ)) [σ.range.FiniteIndex]
    (functorial : ∀ (E : IntermediateField K L) [FiniteDimensional K E]
      (q : A →+* E), (∀ r, q (algebraMap R A r) = algebraMap K E (algebraMap R K r)) →
      ∃ lift : E.fixingSubgroup →* MulAction.stabilizer G (e F.val),
        ∀ h : E.fixingSubgroup, B.onBlock (e F.val) (lift h) = ρ h) :
    IsOpen (τ.range : Set Γ) := by
  obtain ⟨E,f,a,fin,sep,q,hq⟩ := generic_multisection R K A
  let i : E →ₐ[K] L := IsAlgClosed.lift
  haveI : FiniteDimensional K i.fieldRange := Module.Finite.of_surjective
    i.equivFieldRange.toLinearMap i.equivFieldRange.surjective
  obtain ⟨lift,h⟩ := functorial i.fieldRange (i.equivFieldRange.toRingEquiv.toRingHom.comp q)
    (fun r => by
      change i.equivFieldRange (q (algebraMap R A r)) = _
      rw [hq, i.equivFieldRange.commutes])
  haveI : i.fieldRange.fixingSubgroup.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, ← i.fieldRange.finrank_eq_fixingSubgroup_index]
    exact (Module.finrank_pos (R := K) (M := i.fieldRange)).ne'
  exact B.multisection_specialization F σ τ e equivariance comparison hc ρ surj
    i.fieldRange.fixingSubgroup lift h

end Q473Plus.Cad.StalkAction
