import Q473Plus.DualNatural

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact

variable {R M V I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V]

theorem difference_map (a : I → M →ₗ[R] M) (f : M →+ V) :
    (differenceLattice a).toAddSubgroup.map f =
      AddSubgroup.closure {z | ∃ i x, f (a i x - x) = z} := by
  let D := AddSubgroup.closure {z | ∃ i x, f (a i x - x) = z}
  let L : Submodule R M :=
    { carrier := {x | ∀ r : R, f (r • x) ∈ D}
      zero_mem' := by intro r; simp
      add_mem' := by
        intro x y hx hy r
        rw [smul_add,map_add]
        exact D.add_mem (hx r) (hy r)
      smul_mem' := by
        intro c x hx r
        rw [smul_smul]
        exact hx _ }
  have h : differenceLattice a ≤ L := by
    rw [differenceLattice,iSup_le_iff]
    rintro i _ ⟨x,rfl⟩ r
    apply AddSubgroup.subset_closure
    exact ⟨i,r • x,by rw [map_smul,LinearMap.sub_apply,LinearMap.id_apply,smul_sub]⟩
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    simpa only [one_smul] using h hx (1 : R)
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨i,x,rfl⟩
    exact ⟨_,show a i x - x ∈ differenceLattice a from
      (le_iSup (fun j => LinearMap.range (a j - LinearMap.id)) i) (LinearMap.mem_range_self _ x),rfl⟩

end Q473Plus

