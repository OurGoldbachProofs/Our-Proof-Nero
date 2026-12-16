import Q473Plus.Exact.PerfectSimple

namespace Q473Plus.Exact
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K V J : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem perfectAlgebra (S : LieSubalgebra K (Module.End K V))
    (perfect : S.toSubmodule ≤ Submodule.span K
      {z | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = z})
    (W : J → Submodule K V) (decomp : ⨆ j, W j = ⊤)
    (ne : ∀ j, W j ≠ ⊥) (inv : ∀ j, invariantSet S (W j))
    (simple : ∀ j, ∀ T ≤ W j, T ≠ ⊥ → invariantSet S T → W j ≤ T) :
    LieAlgebra.HasTrivialRadical K S := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I ab
  let T := I.toSubmodule.map S.toSubmodule.subtype
  have sub : T ≤ S.toSubmodule := by
    rintro _ ⟨x,hx,rfl⟩
    exact x.property
  have ideal : ∀ a ∈ T, ∀ b ∈ S.toSubmodule, a*b-b*a ∈ T := by
    rintro _ ⟨x,hx,rfl⟩ b hb
    let y : S := ⟨b,hb⟩
    let a : S := x
    have ha : a ∈ I := hx
    have hm : ⁅y,a⁆ ∈ I := I.lie_mem ha
    have hn : ⁅a,y⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem hm
    exact ⟨⁅a,y⁆,hn,rfl⟩
  have lie : ∀ a ∈ S.toSubmodule, ∀ b ∈ S.toSubmodule, a*b-b*a ∈ S.toSubmodule :=
    fun _ ha _ hb => S.lie_mem ha hb
  have comm : ∀ a ∈ T, ∀ b ∈ T, a*b=b*a := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h := LieModule.IsTrivial.trivial (⟨x,hx⟩ : I) (⟨y,hy⟩ : I)
    exact sub_eq_zero.mp (congrArg (fun i : I => i.val.val) h)
  apply bot_unique
  intro z hz
  have le : ⨆ j, W j ≤ LinearMap.ker z.val := by
    refine iSup_le fun j v hv => ?_
    exact perfectSimple S.toSubmodule T sub ideal lie perfect comm (W j) (ne j)
      (inv j) (simple j) z.val ⟨z,hz,rfl⟩ v hv
  rw [decomp] at le
  exact (show z = 0 from Subtype.ext (LinearMap.ker_eq_top.mp (eq_top_iff.mpr le)))

end Q473Plus.Exact

