import Q484.Geometry.Density

namespace Q484.Rank
open Q484.Geometry TopologicalSpace

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- The finite coset argument of Geometry.CyclicMultiple restricted to
the closure of the original cyclic group. -/
theorem component_subset_multiple
    (tr : ∀ a : G, Continuous (fun z : G => a + z))
    (inv : Continuous (fun z : G => -z)) (x : G) {m : ℕ} (hm : 0 < m) :
    componentIn (pointClosure (AddSubgroup.zmultiples x) tr inv) tr inv ≤
      pointClosure (AddSubgroup.zmultiples (m • x)) tr inv := by
  let L := pointClosure (AddSubgroup.zmultiples x) tr inv
  let H := pointClosure (AddSubgroup.zmultiples (m • x)) tr inv
  have hc : IsClosed (H : Set G) := isClosed_closure
  let C : Fin m → Set G := fun i => {y | -(i.val • x) + y ∈ H}
  have hC : ∀ i, IsClosed (C i) := fun i => hc.preimage (tr (-(i.val • x)))
  have cover : ∀ y : L, (y : G) ∈ ⋃ i, C i := by
    intro y
    refine closure_minimal ?_ (isClosed_iUnion_of_finite hC) y.property
    intro z hz
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    have hp : (0 : ℤ) < m := by exact_mod_cast hm
    let i : Fin m := ⟨(k % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos k hp
      omega⟩
    have hi : (i.val : ℤ) = k % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k hp.ne')
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change -(i.val • x) + k • x ∈ H
    apply subset_closure (s := (AddSubgroup.zmultiples (m • x) : Set G))
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨k / (m : ℤ), ?_⟩
    have hcast (a : ℕ) : a • x = (a : ℤ) • x := by simp
    have he : (k / (m : ℤ)) * (m : ℤ) = -(k % (m : ℤ)) + k := by
      rw [mul_comm, Int.emod_def]
      abel
    rw [hcast m, hcast i.val, hi, ← mul_smul, he, add_smul, neg_smul]
  have hopen : IsOpen ((Subtype.val : L → G) ⁻¹' (H : Set G)) := by
    apply isClosed_compl_iff.mp
    let J := {i : Fin m // i.val • x ∉ H}
    have he : ((Subtype.val : L → G) ⁻¹' (H : Set G))ᶜ = ⋃ j : J, (Subtype.val : L → G) ⁻¹' C j.val := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover y)
        change -(i.val • x) + (y : G) ∈ H at hi
        refine Set.mem_iUnion.mpr ⟨⟨i, ?_⟩, hi⟩
        intro h
        exact hy (by simpa using H.add_mem h hi)
      · intro hy
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        change -(j.val.val • x) + (y : G) ∈ H at hj
        intro h
        apply j.property
        have he : j.val.val • x = (y : G) - (-(j.val.val • x) + (y : G)) := by abel
        rw [he]
        exact H.sub_mem h hj
    rw [he]
    exact isClosed_iUnion_of_finite (fun j : J => (hC j.val).preimage continuous_subtype_val)
  have hcl : IsClopen ((Subtype.val : L → G) ⁻¹' (H : Set G)) :=
    ⟨hc.preimage continuous_subtype_val, hopen⟩
  rintro z ⟨w, hw, rfl⟩
  let S := connectedComponent (0 : L)
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hall := (hcl.preimage (show Continuous (Subtype.val : S → L) from continuous_subtype_val)).eq_univ
    ⟨⟨0, mem_connectedComponent⟩, H.zero_mem⟩
  exact (Set.eq_univ_iff_forall.mp hall) ⟨w, hw⟩

theorem component_dense_multiple {B : Type*} [NoetherianSpace G]
    [AddCommGroup B] [TopologicalSpace B]
    (tr : ∀ a : G, Continuous (fun z : G => a + z))
    (inv : Continuous (fun z : G => -z)) (x : G) (i : B →+ G)
    (hi : Function.Injective i) (hc : IsClosedMap i)
    (hr : i.range = componentIn (pointClosure (AddSubgroup.zmultiples x) tr inv) tr inv) :
    ∃ (a : ℕ) (y : B), 0 < a ∧ i y = a • x ∧ Dense (AddSubgroup.zmultiples y : Set B) := by
  let L := pointClosure (AddSubgroup.zmultiples x) tr inv
  let K := identityComponentSubgroup (subgroup_translate L tr) (subgroup_invert L inv)
  letI : NoetherianSpace L := Topology.IsInducing.noetherianSpace (i := L.subtype) ⟨rfl⟩
  letI : Finite (L ⧸ K) :=
    finite_identityComponent_quotient (subgroup_translate L tr) (subgroup_invert L inv)
  let z : L := ⟨x, subset_closure (AddSubgroup.mem_zmultiples x)⟩
  let a := addOrderOf (QuotientAddGroup.mk' K z)
  have ha : 0 < a := addOrderOf_pos _
  have hax : a • x ∈ i.range := by
    rw [hr]
    refine ⟨a • z, ?_, rfl⟩
    have hq : (QuotientAddGroup.mk (a • z) : L ⧸ K) = QuotientAddGroup.mk (0 : L) := by
      change QuotientAddGroup.mk' K (a • z) = QuotientAddGroup.mk' K 0
      rw [map_nsmul, map_zero]
      exact addOrderOf_nsmul_eq_zero _
    simpa using QuotientAddGroup.eq_iff_sub_mem.mp hq
  obtain ⟨y, hy⟩ := hax
  refine ⟨a, y, ha, hy, ?_⟩
  have hsub : (AddSubgroup.zmultiples (a • x) : Set G) ⊆
      i '' closure (AddSubgroup.zmultiples y : Set B) := by
    intro w hw
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    exact ⟨n • y, subset_closure (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩),
      by rw [map_zsmul, hy]⟩
  intro b
  have hb : i b ∈ componentIn L tr inv := by
    rw [← hr]
    exact ⟨b, rfl⟩
  obtain ⟨c, hmem, heq⟩ := closure_minimal hsub (hc _ isClosed_closure)
    (component_subset_multiple tr inv x ha hb)
  exact hi heq ▸ hmem

end Q484.Rank
