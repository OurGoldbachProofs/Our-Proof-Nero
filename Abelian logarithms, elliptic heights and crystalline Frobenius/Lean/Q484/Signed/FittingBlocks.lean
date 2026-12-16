import Mathlib

namespace Q484.Signed
open Module

/-- Fitting decomposition at the dimension of the ambient space. -/
theorem fittingBlocks {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] (E : Module.End K D) :
    ∃ U V : Submodule K D, ∃ (T : Module.End K U) (R : Module.End K V)
      (e : D ≃ₗ[K] U × V), IsNilpotent T ∧ Function.Bijective R ∧
        ∀ x, e (E x) = (T (e x).1, R (e x).2) := by
  let n := finrank K D
  let U := LinearMap.ker (E ^ n)
  let V := LinearMap.range (E ^ n)
  have stable (m : ℕ) (hm : n ≤ m) : LinearMap.ker (E ^ m) = U :=
    Module.End.ker_pow_eq_ker_pow_finrank_of_le hm
  have hc : IsCompl U V := by
    apply (Submodule.isCompl_iff_disjoint U V ?_).mpr
    · rw [Submodule.disjoint_def]
      intro x hx hy
      obtain ⟨y,rfl⟩ := hy
      have hy' : y ∈ LinearMap.ker (E ^ (n+n)) := by
        rw [pow_add]
        exact hx
      rw [stable _ (by omega)] at hy'
      exact hy'
    · rw [add_comm]
      exact (LinearMap.finrank_range_add_finrank_ker (E^n)).symm.le
  have comm (x : D) : (E^n) (E x) = E ((E^n) x) := by
    change (E^n * E) x = (E * E^n) x
    rw [← pow_succ, ← pow_succ']
  have hU : ∀ x ∈ U, E x ∈ U := by
    intro x hx
    change (E^n) (E x) = 0
    rw [comm, show (E^n) x = 0 from hx, map_zero]
  have hV : ∀ x ∈ V, E x ∈ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨E x, comm x⟩
  let T : Module.End K U := E.restrict hU
  let R : Module.End K V := E.restrict hV
  let a := U.prodEquivOfIsCompl V hc
  refine ⟨U,V,T,R,a.symm,?_,?_,?_⟩
  · refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hp (m : ℕ) : ((T ^ m) x : D) = (E ^ m) x.val := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ']
        exact congrArg E ih
    rw [hp]
    exact x.property
  · have hi : Function.Injective R := by
      intro x y h
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hv : x.val - y.val ∈ LinearMap.range (E^n) := V.sub_mem x.property y.property
      obtain ⟨z,hz⟩ := hv
      have hm : z ∈ LinearMap.ker (E ^ (n+1)) := by
        rw [pow_succ', LinearMap.mem_ker, mul_apply_eq_comp, hz, map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val h)
      rw [stable _ (by omega)] at hm
      exact hz.symm.trans (show (E^n) z = 0 from hm)
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  · intro x
    apply a.injective
    rw [a.apply_symm_apply]
    have hx : x = ((a.symm x).1 : D) + ((a.symm x).2 : D) := (a.apply_symm_apply x).symm
    exact (congrArg E hx).trans (map_add E _ _)

end Q484.Signed
