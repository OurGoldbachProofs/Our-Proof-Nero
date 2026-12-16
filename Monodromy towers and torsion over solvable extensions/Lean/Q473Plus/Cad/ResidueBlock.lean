import Q473Plus.Cad.Transport

namespace Q473Plus.Cad.StalkAction

variable {G Γ ι Ω : Type*} [Group G] [Group Γ] [Group Ω] [MulAction G ι]

theorem residue_block (A : StalkAction G Γ ι) (σ : Ω →* G)
    (i : ι) (D : Subgroup Ω) (τ : D →* Γ)
    (hs : ∀ ω, ω ∈ D ↔ σ ω • i = i)
    (ht : ∀ ω : D, A.act (σ ω) i = τ ω) :
    blockImage (MulAction.stabilizer G i) (A.onBlock i) σ.range = τ.range := by
  ext x
  rw [A.mem_image]
  constructor
  · rintro ⟨_, ⟨ω,rfl⟩, hω, rfl⟩
    exact ⟨⟨ω,(hs ω).mpr hω⟩, (ht ⟨ω,(hs ω).mpr hω⟩).symm⟩
  · rintro ⟨ω,rfl⟩
    exact ⟨σ ω, ⟨ω,rfl⟩, (hs ω).mp ω.property, ht ω⟩

theorem residue_open [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (A : StalkAction G Γ ι) (σ : Ω →* G) (i : ι) (D : Subgroup Ω) (τ : D →* Γ)
    (hs : ∀ ω, ω ∈ D ↔ σ ω • i = i)
    (ht : ∀ ω : D, A.act (σ ω) i = τ ω)
    (hc : IsClosed (τ.range : Set Γ))
    [σ.range.FiniteIndex] [(A.onBlock i).range.FiniteIndex] :
    IsOpen (τ.range : Set Γ) := by
  have h := blockImage_finiteIndex (MulAction.stabilizer G i) (A.onBlock i) σ.range
  rw [A.residue_block σ i D τ hs ht] at h
  exact τ.range.isOpen_of_isClosed_of_finiteIndex hc

theorem residue_classes {X : Type*} [Finite ι] (A : StalkAction G Γ ι)
    (σ : X → Ω →* G) (i : X → ι) (D : X → Subgroup Ω) (τ : ∀ x, D x →* Γ)
    (hs : ∀ x ω, ω ∈ D x ↔ σ x ω • i x = i x)
    (ht : ∀ x (ω : D x), A.act (σ x ω) (i x) = τ x ω)
    (R : Set (Subgroup G)) (hr : R.Finite)
    (hrep : ∀ x, ∃ H ∈ R, ∃ a : G, (σ x).range = H.map (MulAut.conj a).toMonoidHom) :
    ∃ T : Set (Subgroup Γ), T.Finite ∧ ∀ x, ∃ H ∈ T, ∃ a : Γ,
      (τ x).range = H.map (MulAut.conj a).toMonoidHom := by
  obtain ⟨T,hT,h⟩ := A.finite_projected R hr (fun x => (σ x).range) i hrep
  refine ⟨T,hT, fun x => ?_⟩
  rw [← A.residue_block (σ x) (i x) (D x) (τ x) (hs x) (ht x)]
  exact h x

end Q473Plus.Cad.StalkAction
