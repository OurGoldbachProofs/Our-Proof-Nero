import Q473Plus.Exact.SimpleCover
namespace Q473Plus.Exact
variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem dual_reduction (ρ τ : G →* Module.End K V) (e : V ≃ₗ[K] Module.Dual K V)
    (adj : ∀ g x y, e (τ g x) y = e x (ρ g⁻¹ y)) (h : CompletelyReducible ρ) :
    CompletelyReducible τ := by
  intro P st
  let D := P.map e.toLinearMap
  have stable : stableUnder ρ ⊤ D.dualCoannihilator := by
    intro g _
    rintro _ ⟨y,hy,rfl⟩
    apply (Submodule.mem_dualCoannihilator _).mpr
    rintro _ ⟨x,hx,rfl⟩
    have t := (Submodule.mem_dualCoannihilator _).mp hy (e (τ g⁻¹ x))
      ⟨_,st g⁻¹ trivial ⟨x,hx,rfl⟩,rfl⟩
    rw [adj,inv_inv] at t
    exact t
  obtain ⟨Q,sq,cq⟩ := h _ stable
  refine ⟨Q.dualAnnihilator.map e.symm.toLinearMap,?_,?_⟩
  · intro g _
    rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
    refine ⟨e (τ g (e.symm f)),?_,e.symm_apply_apply _⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    rw [adj,e.apply_symm_apply]
    exact (Submodule.mem_dualAnnihilator _).mp hf _ (sq g⁻¹ trivial ⟨y,hy,rfl⟩)
  · have c := Subspace.isCompl_dualAnnihilator cq
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at c
    have m := Submodule.isCompl_map e.symm c
    have eq : D.map e.symm.toLinearMap = P := by
      ext x
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        simpa using hz
      · intro hx
        exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply _⟩
    rwa [eq] at m
end Q473Plus.Exact
