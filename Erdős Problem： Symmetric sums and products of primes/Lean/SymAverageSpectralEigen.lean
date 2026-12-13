import Mathlib
open Module Module.End
open scoped InnerProductSpace
namespace Sym.Average

theorem compact_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H)
    (hc : IsCompactOperator A) (hs : A.IsSymmetric)
    (comm : ∀ z, A (U z) = U (A z))
    (orth : ∀ z v : H, ∀ c : ℂ, U v = c • v → ⟪A z, v⟫_ℂ = 0) :
    A = 0 := by
  apply (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hc hs).mp
  intro μ hμ
  by_contra ne
  let E := eigenspace A.toLinearMap μ
  letI : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hc μ ne
  obtain ⟨x,hx,nx⟩ := hμ.exists_hasEigenvector
  letI : Nontrivial E := ⟨⟨⟨x,hx⟩,0,fun he => nx (congrArg Subtype.val he)⟩⟩
  have inv : ∀ z ∈ E, U z ∈ E := by
    intro z hz
    have hz' : A z = μ • z := mem_eigenspace_iff.mp hz
    apply mem_eigenspace_iff.mpr
    change A (U z) = μ • U z
    rw [comm,hz',map_smul]
  let V : Module.End ℂ E := U.toLinearEquiv.toLinearMap.restrict inv
  obtain ⟨c,hc'⟩ := V.exists_eigenvalue
  obtain ⟨v,hv,nv⟩ := hc'.exists_hasEigenvector
  have ev : U v.val = c • v.val := congrArg Subtype.val (mem_eigenspace_iff.mp hv)
  have eq : A v.val = μ • v.val := mem_eigenspace_iff.mp v.property
  have z := orth v.val v.val c ev
  rw [eq,inner_smul_left] at z
  exact nv (Subtype.ext (inner_self_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by simpa using ne))))

#print axioms compact_eq_zero
end Sym.Average
