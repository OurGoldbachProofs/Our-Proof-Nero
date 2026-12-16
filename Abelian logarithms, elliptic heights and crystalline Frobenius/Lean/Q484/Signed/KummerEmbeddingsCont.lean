import Q484.Signed.KummerEmbeddings

namespace Q484.Signed
open Filter Topology
local notation "Ω" => AlgebraicClosure ℚ

/-- A finite basis of a global Krull neighbourhood gives a finite list
of local stabilizers, for any compatible family of embeddings. -/
theorem RationalLocalData.continuous_res (pl : RationalLocalData) (v : RationalPlace) :
    Continuous (pl.res v) := by
  classical
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro s hs
  obtain ⟨D, hfin, hD⟩ := (krullTopology_mem_nhds_one_iff ℚ Ω s).mp hs
  let b := Module.finBasis ℚ D
  have hfix (i : Fin (Module.finrank ℚ D)) :
      ∀ᶠ g : rationalLocalGroup v in 𝓝 1, g (pl.emb v (b i)) = pl.emb v (b i) :=
    (stabilizer_isOpen_of_isIntegral (K := rationalCompletion v) (pl.emb v (b i))).mem_nhds
      (Subgroup.one_mem _)
  filter_upwards [eventually_all.mpr hfix] with g hg
  apply hD
  change pl.res v g ∈ D.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  have he : (pl.res v g).toAlgHom.comp D.val = D.val := by
    apply AlgHom.toLinearMap_injective
    apply b.ext
    intro i
    apply (pl.emb v).injective
    exact (pl.comm v g (b i)).trans (hg i)
  intro x hx
  exact DFunLike.congr_fun he (⟨x,hx⟩ : D)

theorem RationalLocalData.continuous_comp_res (pl : RationalLocalData) (v : RationalPlace)
    {M : Type*} [TopologicalSpace M] {c : (Ω ≃ₐ[ℚ] Ω) → M} (hc : Continuous c) :
    Continuous (fun g => c (pl.res v g)) := hc.comp (pl.continuous_res v)

end Q484.Signed
