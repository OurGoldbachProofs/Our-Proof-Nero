import Mathlib

namespace Q484.Rank

variable (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]

/-- The scalar orbit of a point in a closed additive subgroup stays in it.
This is the density step in the local logarithm argument, paper line 4156. -/
theorem padic_smul_mem_of_closed (H : AddSubgroup M) (hH : IsClosed (H : Set M))
    (a : ℤ_[p]) {x : M} (hx : x ∈ H) : a • x ∈ H := by
  have h : Set.range (fun n : ℤ => (n : ℤ_[p])) ⊆
      (fun b : ℤ_[p] => b • x) ⁻¹' (H : Set M) := by
    rintro _ ⟨n, rfl⟩
    change (n : ℤ_[p]) • x ∈ H
    rw [Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem hx n
  exact closure_minimal h (hH.preimage (continuous_id.smul continuous_const))
    (PadicInt.denseRange_intCast (p := p) a)

/-- A finite module suffices for the lattice step at paper line 4156. -/
theorem closure_eq_padic_span [T2Space M] [Module.Finite ℤ_[p] M]
    (H : AddSubgroup M) :
    closure (H : Set M) = (Submodule.span ℤ_[p] (H : Set M) : Set M) := by
  apply Set.Subset.antisymm
  · exact closure_minimal Submodule.subset_span
      (Submodule.isCompact_of_fg (IsNoetherian.noetherian
        (Submodule.span ℤ_[p] (H : Set M)))).isClosed
  · let N : Submodule ℤ_[p] M :=
      { H.topologicalClosure with
        smul_mem' := fun a _ hx =>
          padic_smul_mem_of_closed p H.topologicalClosure isClosed_closure a hx }
    change Submodule.span ℤ_[p] (H : Set M) ≤ N
    exact Submodule.span_le.mpr subset_closure

end Q484.Rank
