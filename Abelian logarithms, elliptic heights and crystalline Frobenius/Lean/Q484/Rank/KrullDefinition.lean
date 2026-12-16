import Q484.Rank.ProjectionOrbit

namespace Q484.Rank

/-- A basis of the finite intermediate field in a Krull neighborhood
gives a finite list of coefficients witnessing equivariance. -/
theorem finite_definition_of_open (K : Type) [Field K] [CharZero K]
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction (K ≃ₐ[ℚ] K) X] [DistribMulAction (K ≃ₐ[ℚ] K) Y]
    (s : X →+ Y) (hopen : IsOpen {σ : K ≃ₐ[ℚ] K | conjugateAdd σ s = s}) :
    ∃ (r : ℕ) (a : Fin r → K), ∀ σ : K ≃ₐ[ℚ] K,
      (∀ i, σ (a i) = a i) → ∀ x, s (σ • x) = σ • s x := by
  classical
  obtain ⟨L, hfin, hL⟩ := (krullTopology_mem_nhds_one_iff ℚ K _).mp
    (hopen.mem_nhds (conjugateAdd_one s))
  let b := Module.finBasis ℚ L
  refine ⟨Module.finrank ℚ L, fun i => (b i : K), ?_⟩
  intro σ hσ x
  have he : σ.toAlgHom.comp L.val = L.val := by
    apply AlgHom.toLinearMap_injective
    apply b.ext
    exact hσ
  have hm : σ ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact DFunLike.congr_fun he (⟨z, hz⟩ : L)
  have hs : conjugateAdd σ s = s := hL hm
  have hx := DFunLike.congr_fun hs (σ • x)
  change σ • s (σ⁻¹ • σ • x) = s (σ • x) at hx
  rw [inv_smul_smul] at hx
  exact hx.symm

end Q484.Rank
