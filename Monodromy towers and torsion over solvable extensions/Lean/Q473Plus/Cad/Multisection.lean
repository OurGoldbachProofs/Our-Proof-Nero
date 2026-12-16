import Q473Plus.Cad.ResidueSpecialization

namespace Q473Plus.Cad

variable {P Q Γ : Type*} [Group P] [Group Q] [Group Γ]

theorem multisection_index (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (ev : Q →* Γ) (H : Subgroup P) (lift : H →* Q)
    (commutes : ∀ h : H, ev (lift h) = ρ h) :
    ev.range.index ∣ H.index := by
  rw [← Subgroup.index_comap_of_surjective ev.range surj]
  apply Subgroup.index_dvd_of_le
  intro x hx
  exact ⟨lift ⟨x,hx⟩,commutes ⟨x,hx⟩⟩

theorem multisection_finite (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (ev : Q →* Γ) (H : Subgroup P) [H.FiniteIndex] (lift : H →* Q)
    (commutes : ∀ h : H, ev (lift h) = ρ h) :
    ev.range.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff]
  intro h
  have hd := multisection_index ρ surj ev H lift commutes
  rw [h,zero_dvd_iff] at hd
  exact (Subgroup.finiteIndex_iff.mp (inferInstance : H.FiniteIndex)) hd

theorem multisection_open [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [TopologicalSpace Q] [CompactSpace Q]
    (ρ : P →* Γ) (surj : Function.Surjective ρ)
    (ev : Q →* Γ) (cont : Continuous ev) (H : Subgroup P) [H.FiniteIndex]
    (lift : H →* Q) (commutes : ∀ h : H, ev (lift h) = ρ h) :
    IsOpen (ev.range : Set Γ) := by
  haveI := multisection_finite ρ surj ev H lift commutes
  exact ev.range.isOpen_of_isClosed_of_finiteIndex (isCompact_range cont).isClosed

theorem StalkAction.multisection_specialization
    {K L G ι : Type*} [Field K] [Field L] [Algebra K L]
    [Group G] [MulAction G ι] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : StalkAction G Γ ι) (E : IntermediateField K L) (σ : (L ≃ₐ[K] L) →* G)
    (τ : (L ≃ₐ[E] L) →* Γ) (e : (E →ₐ[K] L) ≃ ι)
    (equivariance : ∀ g : L ≃ₐ[K] L, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (comparison : ∀ g : L ≃ₐ[E] L, A.act (σ (g.restrictScalars K)) (e E.val) = τ g)
    (hc : IsClosed (τ.range : Set Γ)) [σ.range.FiniteIndex]
    (ρ : P →* Γ) (surj : Function.Surjective ρ) (H : Subgroup P) [H.FiniteIndex]
    (lift : H →* MulAction.stabilizer G (e E.val))
    (commutes : ∀ h : H, A.onBlock (e E.val) (lift h) = ρ h) :
    IsOpen (τ.range : Set Γ) := by
  haveI := multisection_finite ρ surj (A.onBlock (e E.val)) H lift commutes
  exact A.specialization_open E σ τ e equivariance comparison hc

end Q473Plus.Cad
