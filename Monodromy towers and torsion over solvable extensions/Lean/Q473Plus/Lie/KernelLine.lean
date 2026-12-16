import Q473Plus.Lie.DerivedKernel
namespace Q473Plus.Lie
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L V : Type} [Field K] [AddCommGroup L] [Module K L]
    [AddCommGroup V] [Module K V]

theorem image_solvable {S : Type} [LieRing S] [LieAlgebra K S]
    (B : L →ₗ[K] L →ₗ[K] L) (F : L →ₗ[K] S)
    (onto : Function.Surjective F) (lie : ∀ x y, F (B x y) = ⁅F x,F y⁆)
    (n : ℕ) (van : ∀ x ∈ layer B ⊤ n, F x = 0) : IsSolvable S := by
  have inc (i : ℕ) : (derivedSeries K S i).toSubmodule ≤ (layer B ⊤ i).map F := by
    induction i with
    | zero =>
      intro z _
      obtain ⟨x,rfl⟩ := onto z
      exact ⟨x,by simp [layer],rfl⟩
    | succ i ih =>
      rw [derivedSeries_def,derivedSeriesOfIdeal_succ,LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := ih hx
      obtain ⟨b,hb,rfl⟩ := ih hy
      refine ⟨B a b,?_,lie a b⟩
      rw [layer]
      exact Submodule.subset_span ⟨a,ha,b,hb,rfl⟩
  apply (isSolvable_iff K S).mpr
  refine ⟨n,eq_bot_iff.mpr ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := inc n hy
  rw [van x hx]
  exact LieSubmodule.zero_mem _

theorem kernel_line [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    (B : L →ₗ[K] L →ₗ[K] L) (ρ : L →ₗ[K] Module.End K V)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (rep : ∀ x y, ρ (B x y) = ρ x * ρ y - ρ y * ρ x)
    (n : ℕ) (v : V) (hv : v ≠ 0) (van : ∀ y ∈ layer B ⊤ n, ρ y v = 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ x : L, ∃ c : K, ρ x w = c • w := by
  let W := kernelLayer B ρ n
  letI : Nontrivial W := nontrivial_of_ne (⟨v,van⟩ : W) 0
    (fun e => hv (congrArg Subtype.val e))
  let f : L →ₗ[K] Module.End K W :=
    { toFun := fun x => (ρ x).restrict (kernel_stable B ρ jac rep n x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        change ρ (x+y) z.val = ρ x z.val + ρ y z.val
        rw [map_add,LinearMap.add_apply]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        change ρ (c • x) z.val = c • ρ x z.val
        rw [map_smul,LinearMap.smul_apply] }
  have bracket (x y : L) : f (B x y) = ⁅f x,f y⁆ := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ρ (B x y) z.val = (ρ x * ρ y - ρ y * ρ x) z.val
    rw [rep]
  let S : LieSubalgebra K (Module.End K W) :=
    { LinearMap.range f with
      lie_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨B x y,bracket x y⟩ }
  let F : L →ₗ[K] S := f.codRestrict S.toSubmodule (fun x => ⟨x,rfl⟩)
  letI : IsSolvable S := image_solvable B F (by
      rintro ⟨z,x,rfl⟩
      exact ⟨x,rfl⟩)
    (fun x y => Subtype.ext (bracket x y)) n (by
      intro x hx
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact z.property x hx)
  obtain ⟨χ,hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K S W
  obtain ⟨w,hw⟩ := exists_ne (0 : LieModule.weightSpace W χ)
  refine ⟨w.val.val,fun e => hw (Subtype.ext (Subtype.ext e)),?_⟩
  intro x
  exact ⟨χ (F x),congrArg Subtype.val ((LieModule.mem_weightSpace χ w.val).mp w.property (F x))⟩

end Q473Plus.Lie
