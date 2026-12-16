import Mathlib

namespace Q484.Arch

/-- Shrink local logarithm domains before extracting a finite subcover.
The compact charts retain their original lift and need no compatibility
choices on overlaps. Reindexing by a finite ordinal keeps J small. -/
theorem compact_log_cover {X G I : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (exp : (I → ℂ) → G) (s : X → G)
    (h : ∀ x, ∃ l : X → I → ℂ, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ContinuousOn l U ∧ ∀ y ∈ U, exp (l y) = s y) :
    ∃ (J : Type) (_ : Fintype J) (K : J → Set X) (l : J → I → X → ℂ),
      (∀ j, IsCompact (K j)) ∧ (∀ x, ∃ j, x ∈ K j) ∧
      (∀ j i, ContinuousOn (l j i) (K j)) ∧
      ∀ j x, x ∈ K j → exp (fun i => l j i x) = s x := by
  classical
  choose lift U hopen hmem hcont hexp using h
  have shrink (x : X) : ∃ K : Set X, x ∈ interior K ∧ IsCompact K ∧ K ⊆ U x := by
    obtain ⟨K, hK, hclosed, hsub⟩ :=
      exists_mem_nhds_isClosed_subset ((hopen x).mem_nhds (hmem x))
    exact ⟨K, mem_interior_iff_mem_nhds.mpr hK, hclosed.isCompact, hsub⟩
  choose K hint hcompact hsub using shrink
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hint x⟩)
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨Fin (Fintype.card ↥t), inferInstance, fun j => K (e j).val,
    fun j i x => lift (e j).val x i, fun j => hcompact _, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
    refine ⟨j, ?_⟩
    change x ∈ K (e j).val
    rw [hj]
    exact interior_subset hx
  · intro j i
    exact (continuous_apply i).comp_continuousOn
      ((hcont (e j).val).mono (hsub (e j).val))
  · intro j x hx
    exact hexp (e j).val x (hsub (e j).val hx)

end Q484.Arch
