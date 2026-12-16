import Q473Plus.Volume.Descent

namespace Q473Plus.Volume

open Module
variable {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {d : ℕ}
    (b : Basis (Fin d) K L)
    (lower upper : Submodule ℂ K) (pull : Submodule ℂ L)

/-- Local denominator bounds for each basis vector suffice to build
the entire lower embedding. -/
noncomputable def lowerEmbedding
    (h : ∀ i : Fin d, ∀ f ∈ lower, f • b i ∈ pull) :
    (Fin d → lower) →ₗ[ℂ] pull :=
  let lift : (Fin d → lower) →ₗ[ℂ] (Fin d → K) :=
    LinearMap.pi fun i => lower.subtype.comp (LinearMap.proj i)
  (((b.equivFun.symm.restrictScalars ℂ).toLinearMap).comp lift).codRestrict pull (by
    intro f
    change b.equivFun.symm (fun i => (f i).val) ∈ pull
    rw [Basis.equivFun_symm_apply]
    exact pull.sum_mem fun i _ => h i _ (f i).property)

theorem lowerEmbedding_injective
    (h : ∀ i : Fin d, ∀ f ∈ lower, f • b i ∈ pull) :
    Function.Injective (lowerEmbedding b lower pull h) := by
  intro x y he
  have hxy : b.equivFun.symm (fun i => (x i).val) =
      b.equivFun.symm (fun i => (y i).val) := congrArg Subtype.val he
  exact funext fun i => Subtype.ext (congrFun (b.equivFun.symm.injective hxy) i)

noncomputable def upperEmbedding
    (h : ∀ f ∈ pull, ∀ i : Fin d, b.equivFun f i ∈ upper) :
    pull →ₗ[ℂ] (Fin d → upper) :=
  LinearMap.pi fun i =>
    ((LinearMap.proj i).comp
      ((b.equivFun.restrictScalars ℂ).toLinearMap.comp pull.subtype)).codRestrict upper
      (fun f => h _ f.property i)

theorem upperEmbedding_injective
    (h : ∀ f ∈ pull, ∀ i : Fin d, b.equivFun f i ∈ upper) :
    Function.Injective (upperEmbedding b upper pull h) := by
  intro x y he
  apply Subtype.ext
  apply b.equivFun.injective
  exact funext fun i => congrArg Subtype.val (congrFun he i)

end Q473Plus.Volume
