import Q484.Curve.SigmaFieldSpace
import Q484.Curve.SigmaSimpleProjection

namespace Q484.Curve
open scoped TensorProduct

/-- When every block is unsaturated, each allowed geometric differential is
in the scalar extension of the ground differential algebra. -/
theorem sigmaBalancedSpan {F D E σ : Type*} [Field F] [CharZero F]
    [Ring D] [Algebra ℚ D] [Ring E] [Algebra ℚ E] [Fintype σ]
    {n d m : ℕ} (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (act : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (small : ∀ s, m*n < a s) (u : E)
    (hu : u ∈ sigmaFieldSpace m n a ρ (simpleProjection a T)) :
    ρ u ∈ Submodule.span F (Set.range fun t => ρ (inc t)) := by
  classical
  choose C hC using fun s => hu s (small s)
  let V := Submodule.span F (Set.range fun t => ρ (inc t))
  have lift (z : F ⊗[ℚ] D) : ∃ f ∈ V, ∀ s x,
      simpleProjection a T s (f x) = W z s * simpleProjection a T s x := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,V.zero_mem,by intros; simp⟩
    | add x y hx hy =>
      obtain ⟨f,hf,ef⟩ := hx
      obtain ⟨g,hg,eg⟩ := hy
      refine ⟨f+g,V.add_mem hf hg,fun s v => ?_⟩
      rw [LinearMap.add_apply,map_add,ef,eg,map_add,Pi.add_apply,Matrix.add_mul]
    | tmul c t =>
      refine ⟨c • ρ (inc t),V.smul_mem c (Submodule.subset_span ⟨t,rfl⟩),fun s v => ?_⟩
      have ht : c ⊗ₜ[ℚ] t = c • ((1 : F) ⊗ₜ[ℚ] t) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [ht,map_smul,Pi.smul_apply,LinearMap.smul_apply,map_smul,act,Matrix.smul_mul]
  obtain ⟨z,hz⟩ := W.surjective C
  obtain ⟨f,hf,ef⟩ := lift z
  have he : ρ u = f := by
    apply LinearMap.ext
    intro x
    apply T.injective
    funext i
    obtain ⟨s,r,b⟩ := i
    have e : simpleProjection a T s (ρ u x) = simpleProjection a T s (f x) := by rw [hC,ef,hz]
    exact congrArg (fun M => M r b) e
  rw [he]
  exact hf

end Q484.Curve

