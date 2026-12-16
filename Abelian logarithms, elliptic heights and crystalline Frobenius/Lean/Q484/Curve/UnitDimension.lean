import Mathlib

namespace Q484.Curve

open NumberField NumberField.InfinitePlace NumberField.Units Module

variable {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module (ZMod 2) V]

/-- §12, lines 4523–4525. Dirichlet's decomposition of units, after any
homomorphism to an elementary abelian two-group. -/
theorem unitImageBound
    (q : Additive (𝓞 K)ˣ →+ V) :
    FiniteDimensional (ZMod 2) (Submodule.span (ZMod 2) (Set.range q)) ∧
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range q)) ≤
      NumberField.Units.rank K + 1 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : NumberField.Units.torsion K, ∀ x, x ∈ Subgroup.zpowers g :=
    IsCyclic.exists_generator
  let v : Option (Fin (NumberField.Units.rank K)) → V :=
    fun i => q (Additive.ofMul (Option.elim i g.val (fundSystem K)))
  let S := Submodule.span (ZMod 2) (Set.range v)
  have hv (i) : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have inc : Submodule.span (ZMod 2) (Set.range q) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    obtain ⟨c, hc, _⟩ := exist_unique_eq_mul_prod K u.toMul
    change q (Additive.ofMul u.toMul) ∈ S
    rw [hc, ofMul_mul, map_add, ofMul_prod, map_sum]
    apply S.add_mem
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg c.1)
      rw [← hn, Subgroup.coe_zpow, ofMul_zpow, map_zsmul]
      exact S.toAddSubgroup.zsmul_mem (hv none) _
    · apply S.sum_mem
      intro i _
      rw [ofMul_zpow, map_zsmul]
      exact S.toAddSubgroup.zsmul_mem (hv (some i)) _
  let _ : FiniteDimensional (ZMod 2) S := by
    unfold S
    rw [← Fintype.range_linearCombination (ZMod 2) v]
    infer_instance
  refine ⟨FiniteDimensional.of_injective _ (Submodule.inclusion_injective inc),
    (Submodule.finrank_mono inc).trans ?_⟩
  unfold S
  rw [← Fintype.range_linearCombination (ZMod 2) v]
  simpa using LinearMap.finrank_range_le (Fintype.linearCombination (ZMod 2) v)

theorem unitAndTwoBound
    (places : Fintype.card (InfinitePlace K) ≤ 3)
    (q : Additive (𝓞 K)ˣ →+ V) (two : V) :
    FiniteDimensional (ZMod 2) ((Submodule.span (ZMod 2) (Set.range q) ⊔
      Submodule.span (ZMod 2) {two}) : Submodule (ZMod 2) V) ∧
    finrank (ZMod 2) ((Submodule.span (ZMod 2) (Set.range q) ⊔
      Submodule.span (ZMod 2) {two}) : Submodule (ZMod 2) V) ≤ 4 := by
  obtain ⟨hfin,h⟩ := unitImageBound q
  let _ := hfin
  refine ⟨by infer_instance, ?_⟩
  unfold NumberField.Units.rank at h
  have hs : finrank (ZMod 2) (Submodule.span (ZMod 2) {two}) ≤ 1 := by
    let w : Submodule.span (ZMod 2) {two} := ⟨two, Submodule.subset_span (by simp)⟩
    let f := LinearMap.toSpanSingleton (ZMod 2) (Submodule.span (ZMod 2) {two}) w
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
      exact ⟨a, Subtype.ext ha⟩
    simpa using LinearMap.finrank_le_finrank_of_surjective hf
  have bound := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) (Set.range q))
    (Submodule.span (ZMod 2) {two})
  omega

end Q484.Curve
