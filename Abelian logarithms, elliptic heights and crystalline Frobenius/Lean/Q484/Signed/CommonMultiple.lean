import Mathlib

namespace Q484.Signed

/-- An open subgroup in a compact local group has finite quotient.
Apply this to the local points of the extension with marked fibres. -/
theorem common_local_multiple {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, AddCommGroup (A i)] (U : ∀ i, AddSubgroup (A i))
    [∀ i, Finite (A i ⧸ U i)] :
    ∃ n : ℕ, 0 < n ∧ ∀ i (x : A i), n • x ∈ U i := by
  classical
  letI (i : I) := Fintype.ofFinite (A i ⧸ U i)
  refine ⟨∏ i, Fintype.card (A i ⧸ U i), Finset.prod_pos (fun _ _ => Fintype.card_pos), ?_⟩
  intro i x
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => Fintype.card (A j ⧸ U j))
    (Finset.mem_univ i)
  rw [hk, mul_comm, mul_smul]
  apply (U i).nsmul_mem
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' (U i) (_ • x) = 0
  rw [map_nsmul]
  simpa using card_nsmul_eq_zero (QuotientAddGroup.mk' (U i) x)

/-- A single p-power puts the chosen finite family into all prescribed
small discs. Each input is the convergence of a local formal-group orbit. -/
theorem common_small_disc {I : Type*} [Finite I] {A : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]
    (p : ℕ) (hp : 0 < p) (x : ∀ i, A i) (U : ∀ i, Set (A i))
    (hu : ∀ i, U i ∈ nhds (0 : A i))
    (ht : ∀ i, Filter.Tendsto (fun n : ℕ => p^n • x i) Filter.atTop (nhds 0)) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, m • x i ∈ U i := by
  have ha : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, p^n • x i ∈ U i :=
    Filter.eventually_all.mpr fun i => (ht i).eventually (hu i)
  obtain ⟨n,hn⟩ := ha.exists
  exact ⟨p^n, pow_pos hp _, hn⟩


theorem common_compact_multiple {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalAddGroup (A i)] [∀ i, CompactSpace (A i)]
    (U : ∀ i, OpenAddSubgroup (A i)) :
    ∃ n : ℕ, 0 < n ∧ ∀ i (x : A i), n • x ∈ U i :=
  common_local_multiple (fun i => (U i).toAddSubgroup)

end Q484.Signed
