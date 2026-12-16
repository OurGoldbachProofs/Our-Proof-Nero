import Q484.Rank.Tensor

namespace Q484.Curve
open Module Q484.Rank
open scoped TensorProduct

private theorem integral_tmul_zsmul {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module ℚ W] (m : ℤ) (w : W) :
    ((1 : F) ⊗ₜ[ℚ] (m • w)) = m • ((1 : F) ⊗ₜ[ℚ] w) :=
  map_zsmul (TensorProduct.mk ℚ F W 1) m w

theorem rationalLieTransport {F D S V U : Type*} [Field F] [CharZero F] [DivisionRing D]
    [Algebra ℚ D] [Ring S] [AddCommGroup V] [Module ℚ V] [Module D V]
    [AddCommGroup U] [Module F U]
    (R : (ℚ ⊗[ℤ] S) ≃ₐ[ℚ] D)
    (ρ : (F ⊗[ℚ] D) →ₐ[F] Module.End F U)
    (E : (F ⊗[ℚ] V) ≃ₗ[F] U)
    (h : ∀ (s : S) (v : V), ρ ((1 : F) ⊗ₜ[ℚ] R (rationalTensor S s)) (E (1 ⊗ₜ[ℚ] v)) =
      E (1 ⊗ₜ[ℚ] (R (rationalTensor S s) • v))) (d : D) (v : V) :
    ρ ((1 : F) ⊗ₜ[ℚ] d) (E (1 ⊗ₜ[ℚ] v)) = E (1 ⊗ₜ[ℚ] (d • v)) := by
  obtain ⟨m,hm,s,hs⟩ := rationalTensor_denominator (R.symm d)
  have hr : m • d = R (rationalTensor S s) := by rw [← hs,map_zsmul,R.apply_symm_apply]
  have hu := h s v
  rw [← hr] at hu
  have hd : (m • d) • v = m • (d • v) := by
    rw [← smul_assoc]
  rw [integral_tmul_zsmul (F := F) m d,hd,integral_tmul_zsmul (F := F) m (d • v),map_zsmul,LinearMap.smul_apply,map_zsmul] at hu
  have hz : (m : F) ≠ 0 := by exact_mod_cast hm
  apply (smul_right_injective U hz)
  simpa only [Int.cast_smul_eq_zsmul] using hu

end Q484.Curve

