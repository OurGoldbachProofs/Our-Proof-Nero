import Mathlib

namespace Q484.Height
open NumberField FractionalIdeal
open scoped NumberField nonZeroDivisors

set_option maxHeartbeats 1200000 in
theorem orbit_trace_ideal (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (I : Ideal (𝓞 K)) (hi : I ≠ ⊥)
    (h : differentIdeal (𝓞 K) (𝓞 L) ≤ I.map (algebraMap (𝓞 K) (𝓞 L))) :
    (Module.finrank K L : 𝓞 K) ∈ I := by
  have hmap : I.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := by
    intro he
    exact differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L) (bot_unique (h.trans_eq he))
  rw [differentialIdeal_le_iff (K := K) (L := L) hmap, Submodule.map_le_iff_le_comap] at h
  have hn : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by simpa using hi
  have hm : (Module.finrank K L : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← inv_inv (I : FractionalIdeal (𝓞 K)⁰ K), mem_inv_iff (inv_ne_zero hn)]
    intro x hx
    have he : algebraMap K L x ∈ extendedHom L (𝓞 L) (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      rw [← mem_coeToSubmodule, coeToSubmodule_extendedHom_eq_span]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hx)
    rw [map_inv₀, extendedHom_coeIdeal_eq_map] at he
    have ht := @h (algebraMap K L x) he
    rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, ← FractionalIdeal.coeToSubmodule_one,
      FractionalIdeal.mem_coeToSubmodule, Algebra.trace_algebraMap, nsmul_eq_mul] at ht
    exact ht
  obtain ⟨z,hz,he⟩ := (mem_coeIdeal _).mp hm
  have hz' : z = (Module.finrank K L : 𝓞 K) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_natCast, he]
  exact hz' ▸ hz

open scoped Pointwise

set_option maxHeartbeats 1500000 in
theorem orbit_different_le_smul (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (I : Ideal (𝓞 L))
    (h : differentIdeal (𝓞 K) (𝓞 L) ≤ I) :
    differentIdeal (𝓞 K) (𝓞 L) ≤ σ • I := by
  have hi : I ≠ ⊥ := fun e => differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L)
    (bot_unique (h.trans_eq e))
  have hs : σ • I ≠ ⊥ := by
    intro he
    apply hi
    rw [← inv_smul_smul σ I, he, Ideal.pointwise_smul_def, Ideal.map_bot]
  rw [differentialIdeal_le_iff (K := K) (L := L) hi, Submodule.map_le_iff_le_comap] at h
  rw [differentialIdeal_le_iff (K := K) (L := L) hs, Submodule.map_le_iff_le_comap]
  intro x hx
  change x ∈ ((↑(σ • I) : FractionalIdeal (𝓞 L)⁰ L)⁻¹) at hx
  have hx' : σ.symm x ∈ ((I : FractionalIdeal (𝓞 L)⁰ L)⁻¹) := by
    rw [mem_inv_iff (by simpa using hi)]
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (mem_coeIdeal _).mp hy
    have hz' := Ideal.smul_mem_pointwise_smul σ z I hz
    have he := (mem_inv_iff (by simpa using hs)).mp hx _
      ((mem_coeIdeal _).mpr ⟨σ • z, hz', rfl⟩)
    obtain ⟨u,hu⟩ := (mem_one_iff _).mp he
    refine (mem_one_iff _).mpr ⟨σ⁻¹ • u, ?_⟩
    change σ.symm (algebraMap (𝓞 L) L u) = _
    change algebraMap (𝓞 L) L u = x * σ (algebraMap (𝓞 L) L z) at hu
    rw [hu, map_mul, σ.symm_apply_apply]
  have ht := @h (σ.symm x) hx'
  change Algebra.trace K L (σ.symm x) ∈ (1 : Submodule (𝓞 K) K) at ht
  rw [Algebra.trace_eq_of_algEquiv] at ht
  exact ht

end Q484.Height
