import Q484.Crystal.FrobExtraction

namespace Q484.Crystal

variable {k M L T : Type*} [Field k] [Field M] [Field L] [Field T]
    [Algebra k M] [Algebra k L] [Algebra k T]
    (p : ℕ) [Fact p.Prime] [CharP L p] [CharP k p] [PerfectRing k p]
    (σ : T ≃+* L)
    (hσ : ∀ a : k, σ (algebraMap k T a) =
      algebraMap k L ((frobeniusEquiv k p).symm a))

include hσ in
theorem frob_relative_untwist (g : M →+* L)
    (hg : ∀ a : k, g (algebraMap k M a) =
      algebraMap k L ((frobeniusEquiv k p).symm a)) :
    ∃ φ : M →ₐ[k] T, ∀ x, φ x = σ.symm (g x) := by
  refine ⟨{ toRingHom := σ.symm.toRingHom.comp g, commutes' := ?_ }, fun _ => rfl⟩
  intro a
  change σ.symm (g (algebraMap k M a)) = algebraMap k T a
  rw [hg, ← hσ, σ.symm_apply_apply]

variable [Algebra M L] [IsScalarTower k M L] [Module.Finite M L]

include hσ in
theorem frob_relative_extraction
    (hdeg : Module.finrank (frobenius L p).fieldRange L = p)
    (h : ¬ Algebra.IsSeparable M L) :
    ∃! φ : M →ₐ[k] T, ∀ x, σ (φ x) ^ p = algebraMap M L x := by
  obtain ⟨g,hg,_⟩ := frob_extraction M L p hdeg h
  obtain ⟨φ,hφ⟩ := frob_relative_untwist p σ hσ g (frob_extraction_constant k p g hg)
  have he (x : M) : σ (φ x) ^ p = algebraMap M L x := by
    rw [hφ, σ.apply_symm_apply]
    exact DFunLike.congr_fun hg x
  refine ⟨φ,he,?_⟩
  intro ψ hψ
  apply DFunLike.ext
  intro x
  apply σ.injective
  apply (frobenius L p).injective
  exact (hψ x).trans (he x).symm

end Q484.Crystal
