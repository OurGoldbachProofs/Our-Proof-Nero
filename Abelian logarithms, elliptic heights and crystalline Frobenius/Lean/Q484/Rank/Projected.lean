import Q484.Rank.Maximum

namespace Q484.Rank

open Module

/-- The projection need only be rationally linear. -/
theorem projected_division_max_rank (D : Type*) [DivisionRing D] [Algebra ℚ D]
    {M V W : Type*}
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M]
    [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (U : Submodule ℚ M) (q : V →ₗ[ℚ] W) (hq : Function.Surjective q) :
    ∃ F : M →ₗ[D] V, finrank ℚ (U.map (q.comp (F.restrictScalars ℚ))) =
      min (finrank ℚ U) (finrank ℚ W) := by
  letI : SMulCommClass D ℚ V :=
    ⟨fun a r x => by
      rw [← IsScalarTower.algebraMap_smul D r x,
        ← IsScalarTower.algebraMap_smul D r (a • x), smul_smul, smul_smul,
        Algebra.commutes r a]⟩
  letI : SMulCommClass ℚ D V := ⟨fun r a x => (smul_comm a r x).symm⟩
  let post : (M →ₗ[D] V) →ₗ[ℚ] (M →ₗ[ℚ] W) :=
    { toFun := fun F => q.comp (F.restrictScalars ℚ)
      map_add' := by
        intro F G
        ext x
        exact q.map_add (F x) (G x)
      map_smul' := by
        intro r F
        ext x
        exact q.map_smul r (F x) }
  have heval : ∀ u : M, u ≠ 0 → ∀ w : W, ∃ f ∈ LinearMap.range post, f u = w := by
    intro u hu w
    obtain ⟨v, hv⟩ := hq w
    have h : u ∉ (⊥ : Submodule D M) := by simpa using hu
    obtain ⟨G, _, hG⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule D M) →ₗ[D] V) h v
    exact ⟨post G, ⟨G, rfl⟩, (congrArg q hG).trans hv⟩
  obtain ⟨f, ⟨F, rfl⟩, hr⟩ := exists_maximal_rank (LinearMap.range post) U heval
  exact ⟨F, hr⟩

end Q484.Rank
