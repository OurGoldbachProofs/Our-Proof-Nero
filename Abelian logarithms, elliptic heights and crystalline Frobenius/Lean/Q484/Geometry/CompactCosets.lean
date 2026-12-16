import Q484.Geometry.Multiples

namespace Q484.Geometry

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

theorem compact_sup_zmultiples (U : AddSubgroup G) (hc : IsCompact (U : Set G))
    (x : G) (n : ℕ) (hn : 0 < n) (hx : n • x ∈ U) :
    IsCompact ((U ⊔ AddSubgroup.zmultiples x : AddSubgroup G) : Set G) := by
  have he : ((U ⊔ AddSubgroup.zmultiples x : AddSubgroup G) : Set G) =
      ⋃ i : Fin n, (fun u : G => u + i.val • x) '' (U : Set G) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hy
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
      have hpos : (0 : ℤ) < n := by exact_mod_cast hn
      have hnon := Int.emod_nonneg k hpos.ne'
      have hlt := Int.emod_lt_of_pos k hpos
      let i : Fin n := ⟨(k % n).toNat, by omega⟩
      have hi : (i.val : ℤ) = k % n := Int.toNat_of_nonneg hnon
      refine Set.mem_iUnion.mpr ⟨i, a + (k / (n : ℤ)) • (n • x),
        U.add_mem ha (U.zsmul_mem hx _), ?_⟩
      change a + (k / (n : ℤ)) • (n • x) + i.val • x = a + k • x
      have hdiv : k / (n : ℤ) * n + (i.val : ℤ) = k := by
        rw [hi, Int.emod_def]
        ring
      rw [add_assoc]
      exact congrArg (a + ·) (by
        simpa only [add_smul, mul_smul, natCast_zsmul] using
          congrArg (fun z : ℤ => z • x) hdiv)
    · intro hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      obtain ⟨a, ha, rfl⟩ := hi
      exact AddSubgroup.mem_sup.mpr ⟨a, ha, i.val • x,
        AddSubgroup.mem_zmultiples_iff.mpr ⟨i.val, by simp⟩, rfl⟩
  rw [he]
  exact isCompact_iUnion fun i => hc.image (continuous_id.add continuous_const)

theorem vector_extension_compact_cover {A K V : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    [NormedField K] [AddCommGroup V] [TopologicalSpace V] [Module K V]
    [ContinuousSMul K V] (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (ι : V →+ G) (hi : Continuous ι) (π : G →+ A) (hex : π.ker ≤ ι.range)
    (ho : IsOpenMap π) (U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (hU : IsCompact (U : Set G)) (x : G) :
    ∃ H : AddSubgroup G, IsCompact (H : Set G) ∧ x ∈ H := by
  obtain ⟨n, hn, hx⟩ := vector_extension_positive_multiple p hp hc ι hi π hex ho U hu x
  exact ⟨_, compact_sup_zmultiples U hU x n hn hx,
    (le_sup_right : AddSubgroup.zmultiples x ≤ U ⊔ AddSubgroup.zmultiples x)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul x⟩)⟩

theorem vector_extension_compact_image {A K V H : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    [NormedField K] [AddCommGroup V] [TopologicalSpace V] [Module K V]
    [ContinuousSMul K V] [AddCommGroup H] [TopologicalSpace H]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (ι : V →+ G) (hi : Continuous ι) (π : G →+ A) (hex : π.ker ≤ ι.range)
    (ho : IsOpenMap π) (U : AddSubgroup G) (hu : IsOpen (U : Set G))
    (hU : IsCompact (U : Set G)) (f : G →+ H) (hf : Continuous f) (x : G) :
    ∃ S : AddSubgroup H, IsCompact (S : Set H) ∧ f x ∈ S := by
  obtain ⟨T, ht, hx⟩ :=
    vector_extension_compact_cover p hp hc ι hi π hex ho U hu hU x
  exact ⟨T.map f, ht.image hf, AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩⟩

end Q484.Geometry
