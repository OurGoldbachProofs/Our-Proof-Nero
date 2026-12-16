import Q473Plus.Exact.PhaseColumns

noncomputable section
namespace Q473Plus.Exact
open Module Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem span_of_lattice_nhds (L : Submodule ℤ_[p] (ι → ℚ_[p]))
    (h : (L : Set (ι → ℚ_[p])) ∈ 𝓝 0) :
    Submodule.span ℚ_[p] (L : Set (ι → ℚ_[p])) = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro v _
  have ht : Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n • v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).smul
        (tendsto_const_nhds (x := v))
  obtain ⟨n,hn⟩ := (ht.eventually h).exists
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hm := (Submodule.span ℚ_[p] (L : Set (ι → ℚ_[p]))).smul_mem
    ((p : ℚ_[p]) ^ n)⁻¹ (Submodule.subset_span hn)
  simpa only [inv_smul_smul₀ (pow_ne_zero n hp)] using hm

theorem columnBasis_of_span (L : Submodule ℤ_[p] (ι → ℚ_[p])) (hfg : L.FG)
    (hs : Submodule.span ℚ_[p] (L : Set (ι → ℚ_[p])) = ⊤) :
    ∃ B V : Matrix ι ι ℚ_[p], B * V = 1 ∧ L = columnLattice B := by
  classical
  letI : Submodule.IsLattice ℚ_[p] L := Submodule.IsLattice.of_fg ℚ_[p] hfg
  letI : Submodule.IsFullLattice ℚ_[p] L := { span_eq_top := hs }
  letI := Submodule.IsLattice.free ℚ_[p] L
  letI := Submodule.IsLattice.finite ℚ_[p] L
  let t := Pi.basisFun ℚ_[p] ι
  let a := finBasis ℤ_[p] L
  let b := a.reindex ((a.extendOfIsFullLattice ℚ_[p]).indexEquiv t)
  let c := b.extendOfIsFullLattice ℚ_[p]
  refine ⟨t.toMatrix c, c.toMatrix t, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  have eq : (fun j => fun i => t.toMatrix c i j) = L.subtype ∘ b := by
    funext j i
    simp [t, c, Basis.toMatrix_apply]
  rw [columnLattice, eq, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

theorem columnBasis (L : Submodule ℤ_[p] (ι → ℚ_[p])) (hfg : L.FG)
    (h : (L : Set (ι → ℚ_[p])) ∈ 𝓝 0) :
    ∃ B V : Matrix ι ι ℚ_[p], B * V = 1 ∧ L = columnLattice B :=
  columnBasis_of_span L hfg (span_of_lattice_nhds L h)

end Q473Plus.Exact
