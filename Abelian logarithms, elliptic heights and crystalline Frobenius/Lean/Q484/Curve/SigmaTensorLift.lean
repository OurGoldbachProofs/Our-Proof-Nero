import Q484.Curve.SigmaRingBlocks
import Q484.Curve.SigmaBlockDimension

namespace Q484.Curve
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped TensorProduct Classical
set_option maxHeartbeats 1600000

variable {F D E σ k : Type*} [Field F] [CharZero F] [Field k] [Algebra k F]
    [Ring D] [Algebra ℚ D] [Ring E] [Algebra ℚ E]
    {n d : ℕ} [NeZero n] (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (act : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (τ : F ≃ₐ[k] F) (G : (Fin d → F) ≃ₛₗ[τ.toRingEquiv.toRingHom] (Fin d → F))
    (comm : ∀ t x, G (ρ (inc t) x) = ρ (inc t) (G x))

include act comm in
theorem sigmaTensorLift (u : (F ⊗[ℚ] D) ≃ₐ[ℚ] (F ⊗[ℚ] D)) (hu : ∀ (c : F) (r : D), u (c ⊗ₜ[ℚ] r) = τ c ⊗ₜ[ℚ] r) (x : Fin d → F) (z : F ⊗[ℚ] D) :
      ∃ y, (∀ i, simpleProjection a T i y = W z i * simpleProjection a T i x) ∧
        ∀ i, simpleProjection a T i (G y) = W (u z) i * simpleProjection a T i (G x) := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp,by intro i; rw [map_zero G]; simp⟩
    | add z w hz hw =>
      obtain ⟨y,hy,hgy⟩ := hz
      obtain ⟨v,hv,hgv⟩ := hw
      refine ⟨y+v,fun i => ?_,fun i => ?_⟩
      · rw [map_add,hy,hv,map_add,Pi.add_apply,Matrix.add_mul]
      · rw [map_add,map_add,hgy,hgv,map_add,map_add,Pi.add_apply,Matrix.add_mul]
    | tmul c r =>
      have ht (b : F) : b ⊗ₜ[ℚ] r = b • ((1 : F) ⊗ₜ[ℚ] r) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      refine ⟨c • ρ (inc r) x,fun i => ?_,fun i => ?_⟩
      · rw [ht,map_smul W,Pi.smul_apply,map_smul (simpleProjection a T i),act,Matrix.smul_mul]
      · rw [hu]
        change simpleProjection a T i (G (c • ρ (inc r) x)) =
          W (τ c ⊗ₜ[ℚ] r) i * simpleProjection a T i (G x)
        rw [map_smulₛₗ,comm,ht,map_smul W,Pi.smul_apply,map_smul (simpleProjection a T i),act,Matrix.smul_mul]
        all_goals rfl

end Q484.Curve

