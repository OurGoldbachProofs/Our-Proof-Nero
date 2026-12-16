import Q484.Rank.Maximum

namespace Q484.Rank

open Module

/-- §11, the rational rank on the space of left D-linear maps.
Only the base field needs to commute with the acting scalars. -/
theorem division_max_rank (D : Type*) [DivisionRing D] [Algebra ℚ D]
    {M : Type*} (V : Type*)
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M]
    [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
    [FiniteDimensional ℚ V] (U : Submodule ℚ M) :
    ∃ F : M →ₗ[D] V, finrank ℚ (U.map (F.restrictScalars ℚ)) =
      min (finrank ℚ U) (finrank ℚ V) := by
  let S : Submodule ℚ (M →ₗ[ℚ] V) :=
    { carrier := {f | ∀ (a : D) (x : M), f (a • x) = a • f x}
      zero_mem' := by intro a x; simp
      add_mem' := by
        intro f g hf hg a x
        exact (congrArg₂ (· + ·) (hf a x) (hg a x)).trans (smul_add a (f x) (g x)).symm
      smul_mem' := by
        intro q f hf a x
        change q • f (a • x) = a • q • f x
        rw [hf a x, ← IsScalarTower.algebraMap_smul D q (a • f x),
          ← IsScalarTower.algebraMap_smul D q (f x), smul_smul, smul_smul,
          Algebra.commutes q a] }
  have heval : ∀ u : M, u ≠ 0 → ∀ v : V, ∃ F ∈ S, F u = v := by
    intro u hu v
    have h : u ∉ (⊥ : Submodule D M) := by simpa using hu
    obtain ⟨G, _, hG⟩ := LinearMap.exists_extend_of_notMem
      (0 : (⊥ : Submodule D M) →ₗ[D] V) h v
    exact ⟨G.restrictScalars ℚ, fun a x => G.map_smul a x, hG⟩
  obtain ⟨f, hf, hr⟩ := exists_maximal_rank S U heval
  let F : M →ₗ[D] V :=
    { toFun := f
      map_add' := fun x y => f.map_add x y
      map_smul' := fun a x => hf a x }
  exact ⟨F, hr⟩

end Q484.Rank
