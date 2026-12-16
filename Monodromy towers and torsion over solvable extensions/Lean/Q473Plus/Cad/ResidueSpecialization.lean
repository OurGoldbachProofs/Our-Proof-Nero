import Q473Plus.Cad.ResidueOrbit

namespace Q473Plus.Cad.StalkAction

variable {K L G Γ ι : Type*} [Field K] [Field L] [Algebra K L]
  [Group G] [Group Γ] [MulAction G ι]

theorem specialization_image (A : StalkAction G Γ ι)
    (E : IntermediateField K L) (σ : (L ≃ₐ[K] L) →* G)
    (τ : (L ≃ₐ[E] L) →* Γ) (e : (E →ₐ[K] L) ≃ ι)
    (equivariance : ∀ g : L ≃ₐ[K] L, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (comparison : ∀ g : L ≃ₐ[E] L, A.act (σ (g.restrictScalars K)) (e E.val) = τ g) :
    blockImage (MulAction.stabilizer G (e E.val)) (A.onBlock (e E.val)) σ.range =
      τ.range := by
  ext x
  rw [A.mem_image]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,hg,rfl⟩
    have fixed := (residue_stabilizer E g).mp
      (e.injective ((equivariance g).trans hg))
    let u : L ≃ₐ[E] L := { g.toRingEquiv with commutes' := fixed }
    exact ⟨u,(comparison u).symm⟩
  · rintro ⟨g,rfl⟩
    refine ⟨σ (g.restrictScalars K), ⟨_,rfl⟩, ?_,comparison g⟩
    rw [← equivariance, (residue_stabilizer E _).mpr (fun x => g.commutes x)]

theorem specialization_open [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : StalkAction G Γ ι) (E : IntermediateField K L) (σ : (L ≃ₐ[K] L) →* G)
    (τ : (L ≃ₐ[E] L) →* Γ) (e : (E →ₐ[K] L) ≃ ι)
    (equivariance : ∀ g : L ≃ₐ[K] L, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (comparison : ∀ g : L ≃ₐ[E] L, A.act (σ (g.restrictScalars K)) (e E.val) = τ g)
    (hc : IsClosed (τ.range : Set Γ))
    [σ.range.FiniteIndex] [(A.onBlock (e E.val)).range.FiniteIndex] :
    IsOpen (τ.range : Set Γ) := by
  have h := blockImage_finiteIndex (MulAction.stabilizer G (e E.val))
    (A.onBlock (e E.val)) σ.range
  rw [A.specialization_image E σ τ e equivariance comparison] at h
  exact τ.range.isOpen_of_isClosed_of_finiteIndex hc

theorem specialization_classes {X : Type*} [Finite ι] (A : StalkAction G Γ ι)
    (E : X → IntermediateField K L) (σ : X → (L ≃ₐ[K] L) →* G)
    (τ : ∀ x, (L ≃ₐ[E x] L) →* Γ) (e : ∀ x, (E x →ₐ[K] L) ≃ ι)
    (equivariance : ∀ x, ∀ g : L ≃ₐ[K] L,
      e x (g.toAlgHom.comp (E x).val) = σ x g • e x (E x).val)
    (comparison : ∀ x, ∀ g : L ≃ₐ[E x] L,
      A.act (σ x (g.restrictScalars K)) (e x (E x).val) = τ x g)
    (R : Set (Subgroup G)) (hr : R.Finite)
    (rep : ∀ x, ∃ H ∈ R, ∃ a : G, (σ x).range = H.map (MulAut.conj a).toMonoidHom) :
    ∃ T : Set (Subgroup Γ), T.Finite ∧ ∀ x, ∃ H ∈ T, ∃ a : Γ,
      (τ x).range = H.map (MulAut.conj a).toMonoidHom := by
  obtain ⟨T,hT,h⟩ := A.finite_projected R hr (fun x => (σ x).range)
    (fun x => e x (E x).val) rep
  refine ⟨T,hT,fun x => ?_⟩
  rw [← A.specialization_image (E x) (σ x) (τ x) (e x) (equivariance x) (comparison x)]
  exact h x

end Q473Plus.Cad.StalkAction
