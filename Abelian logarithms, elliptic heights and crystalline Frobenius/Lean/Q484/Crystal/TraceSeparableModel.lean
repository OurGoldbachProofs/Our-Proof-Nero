import Mathlib

namespace Q484.Crystal

/-- A model over the relative separable closure of k(j) in L. -/
theorem trace_separable_model (k : Type*) {L : Type*} [Field k] [Field L] [Algebra k L]
    (j : L) :
    let K := (separableClosure (IntermediateField.adjoin k {j}) L).toSubfield
    (∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b) ∧
      ∃ T : WeierstrassCurve K, ∃ _ : T.IsElliptic, (T.map K.subtype).j = j := by
  classical
  let A := IntermediateField.adjoin k ({j} : Set L)
  let K := (separableClosure A L).toSubfield
  have hj : j ∈ A := IntermediateField.subset_adjoin k {j} (Set.mem_singleton j)
  have hjK : j ∈ K :=
    (separableClosure A L).algebraMap_mem (⟨j,hj⟩ : A)
  refine ⟨fun _ hb => mem_separableClosure_iff.mp hb,
    WeierstrassCurve.ofJ (⟨j,hjK⟩ : K), inferInstance, ?_⟩
  rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j]
  rfl

end Q484.Crystal
