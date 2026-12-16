import Q473Plus.Volume.Assembly

namespace Q473Plus.Volume

variable {ι A : Type} [AddCommGroup A] [Module ℂ A]
    (F : ι → ℕ → Submodule ℂ A)
    {W : ι → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (restriction : ∀ v j, F v j →ₗ[ℂ] W v)

/-- Intersect the individual vanishing filtrations inside the original
space of global sections. No disjointness between different rays is used. -/
noncomputable def simultaneousRestriction (j : ℕ) :
    ↥(⨅ v, F v j) →ₗ[ℂ] (∀ v, W v) :=
  LinearMap.pi fun v => (restriction v j).comp
    (Submodule.inclusion (iInf_le (fun u => F u j) v))

variable (exactness : ∀ v j (s : F v j), restriction v j s = 0 → s.val ∈ F v (j+1))

include exactness in
theorem successor_mem (j : ℕ)
    (s : LinearMap.ker (simultaneousRestriction F restriction j)) :
    s.val.val ∈ ⨅ v, F v (j+1) := by
  apply (Submodule.mem_iInf _).mpr
  intro v
  have h := LinearMap.mem_ker.mp s.property
  exact exactness v j (Submodule.inclusion (iInf_le (fun u => F u j) v) s.val)
    (congrFun h v)

noncomputable def advanceRestriction (j : ℕ) :
    LinearMap.ker (simultaneousRestriction F restriction j) →ₗ[ℂ]
      ↥(⨅ v, F v (j+1)) :=
  LinearMap.codRestrict _
    ((⨅ v, F v j).subtype.comp (LinearMap.ker (simultaneousRestriction F restriction j)).subtype)
    (successor_mem F restriction exactness j)

include exactness in
theorem advanceRestriction_injective (j : ℕ) :
    Function.Injective (advanceRestriction F restriction exactness j) := by
  intro x y h
  have he := congrArg (fun z : ↥(⨅ v, F v (j+1)) => z.val) h
  exact Subtype.ext (Subtype.ext he)

variable [FiniteDimensional ℂ A] [∀ v, FiniteDimensional ℂ (W v)]
    {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]

/-- Only the single-divisor restriction sequences and the final
extension map are required to construct the simultaneous filtration. -/
noncomputable def restrictionsOfFiltrations (m : ℕ)
    (extend : ↥(⨅ v, F v m) →ₗ[ℂ] P) (hinj : Function.Injective extend) :
    Restrictions ι m where
  V j := ↥(⨅ v, F v j)
  W := W
  P := P
  restrict j _ := simultaneousRestriction F restriction j
  advance j _ := advanceRestriction F restriction exactness j
  advance_injective j _ := advanceRestriction_injective F restriction exactness j
  extend := extend
  extend_injective := hinj

end Q473Plus.Volume
