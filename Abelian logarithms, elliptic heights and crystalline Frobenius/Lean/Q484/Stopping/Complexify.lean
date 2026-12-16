import Q484.Stopping.Space

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

theorem equationSpace_coordinate (F : Set (κ → ℤ)) {v : κ → ℂ}
    (hv : v ∈ equationSpace ℂ F) (c : ℂ →ₗ[ℚ] ℚ) :
    (fun i => c (v i)) ∈ equationSpace ℚ F := by
  apply (equationSpace_iff _ _ _).mpr
  intro f hf
  have h := congrArg c ((equationSpace_iff _ _ _).mp hv f hf)
  rw [integralForm_apply, map_sum, map_zero] at h
  rw [integralForm_apply, ← h]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [zsmul_eq_mul] using (map_zsmul c (f i) (v i)).symm

private theorem equationSpace_expand {ι : Type*} (b : Module.Basis ι ℚ ℂ)
    (v : κ → ℂ) (s : Finset ι) (hs : ∀ i, (b.repr (v i)).support ⊆ s) :
    (∑ j ∈ s, b j • (fun i => (b.coord j (v i) : ℂ))) = v := by
  classical
  funext i
  rw [Finset.sum_apply]
  calc
    _ = ∑ j ∈ s, b.repr (v i) j • b j := by
      apply Finset.sum_congr rfl
      intro j _
      change b j * (b.repr (v i) j : ℂ) = _
      rw [Rat.smul_def, mul_comm]
    _ = ∑ j ∈ (b.repr (v i)).support, b.repr (v i) j • b j := by
      symm
      apply Finset.sum_subset (hs i)
      intro j _ hj
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
    _ = v i := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        b.linearCombination_repr (v i)

theorem equationSpace_complexify (F : Set (κ → ℤ)) :
    equationSpace ℂ F = Submodule.span ℂ
      ((fun v : κ → ℚ => fun i => (v i : ℂ)) '' (equationSpace ℚ F : Set (κ → ℚ))) := by
  classical
  apply le_antisymm
  · intro v hv
    let b := Module.Free.chooseBasis ℚ ℂ
    let s := Finset.univ.biUnion fun i => (b.repr (v i)).support
    have hs : ∀ i, (b.repr (v i)).support ⊆ s := by
      intro i j hj
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
    rw [← equationSpace_expand b v s hs]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_, equationSpace_coordinate F hv (b.coord j), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact (equationSpace_rat F v).mp hv

end Q484.Stopping



