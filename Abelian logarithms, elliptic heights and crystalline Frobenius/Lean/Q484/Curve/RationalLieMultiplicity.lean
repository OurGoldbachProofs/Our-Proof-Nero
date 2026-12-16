import Q484.Curve.RegularLieMultiplicity
import Q484.Curve.RegularBlockRank
import Q484.Curve.SplitLieMultiplicity
import Q484.Curve.AllEndIntertwine

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix Classical

set_option maxHeartbeats 1500000 in
theorem rationalLieMultiplicity {F D σ : Type} [Field F] [CharZero F] [DivisionRing D]
    [Algebra ℚ D] [FiniteDimensional ℚ D] [Fintype σ] {n : ℕ}
    {V U : Type*} [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
    [FiniteDimensional ℚ V] [AddCommGroup U] [Module F U]
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (ρ : (F ⊗[ℚ] D) →ₐ[F] Module.End F U) (a : σ → ℕ)
    (T : U ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F))
    (hT : ∀ (s : σ) (r : F ⊗[ℚ] D) (p : Fin (a s)) (x : U),
      (fun v => T (ρ r x) ⟨s,v,p⟩) = W r s *ᵥ (fun v => T x ⟨s,v,p⟩))
    (E : (F ⊗[ℚ] V) ≃ₗ[F] U)
    (he : ∀ (d : D) (v : V), ρ ((1 : F) ⊗ₜ[ℚ] d) (E (1 ⊗ₜ[ℚ] v)) =
      E (1 ⊗ₜ[ℚ] (d • v))) (s : σ) : a s = finrank D V * n := by
  have hn : 0 < n := by
    by_contra! hz
    have h : n = 0 := by omega
    subst n
    exact zero_ne_one (W.injective (Subsingleton.elim (W 0) (W 1)))
  let o : Fin n := ⟨0,hn⟩
  let z := W.symm (lieUnit s o o)
  let ψ := E.symm.conj.toLinearMap.comp ρ.toLinearMap
  have hψ (a b : F) (d : D) (v : V) :
      ψ (a ⊗ₜ[ℚ] d) (b ⊗ₜ[ℚ] v) = a • (b ⊗ₜ[ℚ] (d • v)) := by
    change E.symm (ρ (a ⊗ₜ[ℚ] d) (E (b ⊗ₜ[ℚ] v))) = _
    have ha : a ⊗ₜ[ℚ] d = a • ((1 : F) ⊗ₜ[ℚ] d) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have hb (w : V) : b ⊗ₜ[ℚ] w = b • ((1 : F) ⊗ₜ[ℚ] w) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [ha,hb,hb,map_smul,map_smul,LinearMap.smul_apply,map_smul,map_smul,he,map_smul,
      E.symm_apply_apply]
  have hr : LinearMap.range (ρ z) = (LinearMap.range (ψ z)).map E.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨ψ z (E.symm x),⟨_,rfl⟩,?_⟩
      change E (E.symm (ρ z (E (E.symm x)))) = _
      rw [E.apply_symm_apply,E.apply_symm_apply]
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨E x,?_⟩
      change _ = E (E.symm (ρ z (E x)))
      rw [E.apply_symm_apply]
  rw [← splitLieMultiplicity W ρ a T hT s o,hr,← (E.submoduleMap (LinearMap.range (ψ z))).finrank_eq,
    regularLieMultiplicity F D V ψ hψ z, regularLieUnitRank W s o]

end Q484.Curve

