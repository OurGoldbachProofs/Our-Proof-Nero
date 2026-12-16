import Q484.SignedFull.Mordell

namespace Q484.Signed
open scoped TensorProduct
open Module

variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

theorem mordell_basis
    (b : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
    (u : Fin (finrank ℤ G) → G)
    (hu : ∀ i, (Submodule.torsion ℤ G).mkQ (u i) = b i) :
    ∃ d : Basis (Fin (finrank ℚ (ℚ ⊗[ℤ] G))) ℚ (ℚ ⊗[ℤ] G),
      ∀ i, d i = (1 : ℚ) ⊗ₜ[ℤ] u (finCongr (mordell_finrank G) i) := by
  let e := LinearEquiv.ofBijective _ (mordell_quotient_bijective G)
  refine ⟨((b.baseChange ℚ).map e.symm).reindex (finCongr (mordell_finrank G)).symm, ?_⟩
  intro i
  rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
  apply e.symm_apply_eq.mpr
  change (b.baseChange ℚ) _ = (Submodule.torsion ℤ G).mkQ.baseChange ℚ _
  rw [LinearMap.baseChange_tmul, hu, Basis.baseChange_apply]

end Q484.Signed
