import Q484.Curve.HodgeBlocks

namespace Q484.Curve
open Module
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
set_option maxHeartbeats 1800000

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable
  (τ : (ℂ ⊗[ℚ] M) →+ (ℂ ⊗[ℚ] M))
  (hτ : ∀ (z : ℂ) (x : M), τ (z ⊗ₜ[ℚ] x) = (conj z) ⊗ₜ[ℚ] x)

include hτ in
private theorem span_conjugate_hodge_smul (z : ℂ) (x : ℂ ⊗[ℚ] M) :
    τ (z • x) = conj z • τ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b x => rw [TensorProduct.smul_tmul', smul_eq_mul, hτ, hτ, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]

include hτ in
private theorem span_conjugate_hodge_action {B : Type*} [Ring B] [Algebra ℚ B]
    [Module B M] [IsScalarTower ℚ B M] (b : B) (x : ℂ ⊗[ℚ] M) :
    τ (hodgeAction B M ((1 : ℂ) ⊗ₜ[ℚ] b) x) =
      hodgeAction B M ((1 : ℂ) ⊗ₜ[ℚ] b) (τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul c x => rw [hodgeAction_tmul, one_smul, hτ, hτ, hodgeAction_tmul, one_smul]

include hτ in
private theorem span_conjugate_hodge_tensor {B : Type*} [Ring B] [Algebra ℚ B]
    [Module B M] [IsScalarTower ℚ B M] (v : ℂ ⊗[ℚ] B) :
    ∃ w : ℂ ⊗[ℚ] B, ∀ x : ℂ ⊗[ℚ] M,
      τ (hodgeAction B M v x) = hodgeAction B M w (τ x) := by
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add v w hv hw =>
    obtain ⟨u,hu⟩ := hv
    obtain ⟨t,ht⟩ := hw
    exact ⟨u+t,fun x => by simp only [map_add, LinearMap.add_apply, hu, ht]⟩
  | tmul z b =>
    refine ⟨conj z ⊗ₜ[ℚ] b, fun x => ?_⟩
    have h (c : ℂ) : c ⊗ₜ[ℚ] b = c • ((1 : ℂ) ⊗ₜ[ℚ] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h z, h (conj z), map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      span_conjugate_hodge_smul τ hτ, span_conjugate_hodge_action τ hτ]

variable {R B : Type*} [Ring R] [Ring B] [Algebra ℚ R] [Algebra ℚ B]
  [Module R M] [IsScalarTower ℚ R M] [Module B M] [IsScalarTower ℚ B M]


private theorem hodge_span_period_natural {T : Type*} [AddCommGroup T] [Module ℂ T] (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T)
    (r : R) (f : Module.End ℂ T)
    (h : ∀ x : M, period ((1 : ℂ) ⊗ₜ[ℚ] (r • x)) = f (period ((1 : ℂ) ⊗ₜ[ℚ] x)))
    (x : ℂ ⊗[ℚ] M) :
    period (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r) x) = f (period x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    have hz : z ⊗ₜ[ℚ] x = z • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, map_smul, map_smul, map_smul, hodgeAction_tmul, one_smul, h]

variable {F E : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [AddCommGroup E] [Module ℚ E] {d : ℕ}

theorem hodge_matches_span
    (der : E → Matrix (Fin d) (Fin d) F)
    (inc : R →ₗ[ℚ] E) (ground : B →ₗ[ℚ] E)
    (hspan : ∀ r : R, der (inc r) ∈ Submodule.span F (Set.range fun b : B => der (ground b)))
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] (Fin d → ℂ))
    (detect : ∀ x y, period x = period y → H x = H y)
    (natural : ∀ (r : R) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (r • x)) =
      (der (inc r)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (standard : ∀ (b : B) (x : M), period ((1 : ℂ) ⊗ₜ[ℚ] (b • x)) =
      (der (ground b)).map (algebraMap F ℂ) *ᵥ period ((1 : ℂ) ⊗ₜ[ℚ] x))
    (r : R) :
    ∃ v w : ℂ ⊗[ℚ] B,
      H.comp (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r)) = H.comp (hodgeAction B M v) ∧
      (1-H).comp (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r)) = (1-H).comp (hodgeAction B M w) := by
  let τ := hodgeConjugation M
  have hτ : ∀ (z : ℂ) (x : M), τ (z ⊗ₜ[ℚ] x) = (conj z) ⊗ₜ[ℚ] x :=
    hodgeConjugation_tmul
  change ∀ x, τ (H x) = (1-H) (τ x) at swap
  have lift (P : Matrix (Fin d) (Fin d) F)
      (hp : P ∈ Submodule.span F (Set.range fun b : B => der (ground b))) :
      ∃ v : ℂ ⊗[ℚ] B, ∀ x : ℂ ⊗[ℚ] M, period (hodgeAction B M v x) =
        P.map (algebraMap F ℂ) *ᵥ period x := by
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      exact ⟨(1 : ℂ) ⊗ₜ[ℚ] b, hodge_span_period_natural period b
        (Matrix.toLin' ((der (ground b)).map (algebraMap F ℂ))) (standard b)⟩
    | zero => exact ⟨0,by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨v,hv⟩ := hy
      obtain ⟨w,hw⟩ := hz
      refine ⟨v+w,fun x => ?_⟩
      have eq : (y+z).map (algebraMap F ℂ) =
          y.map (algebraMap F ℂ) + z.map (algebraMap F ℂ) := by ext; simp
      rw [map_add,LinearMap.add_apply,map_add,hv,hw,eq,Matrix.add_mulVec]
    | smul c y _ hy =>
      obtain ⟨v,hv⟩ := hy
      refine ⟨algebraMap F ℂ c • v,fun x => ?_⟩
      have eq : (c • y).map (algebraMap F ℂ) =
          algebraMap F ℂ c • y.map (algebraMap F ℂ) := by ext; simp
      rw [map_smul,LinearMap.smul_apply,map_smul,hv,eq,Matrix.smul_mulVec]
  obtain ⟨v,hv⟩ := lift _ (hspan r)
  obtain ⟨w,hw⟩ := span_conjugate_hodge_tensor τ hτ v
  have he (x : ℂ ⊗[ℚ] M) :
      H (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r) x) = H (hodgeAction B M v x) := by
    apply detect
    rw [hv]
    exact hodge_span_period_natural period r
      (Matrix.toLin' ((der (inc r)).map (algebraMap F ℂ))) (natural r) x
  refine ⟨v,w,LinearMap.ext he,?_⟩
  have inv (x : ℂ ⊗[ℚ] M) : τ (τ x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c x => rw [hτ, hτ, starRingEnd_self_apply]
  apply LinearMap.ext
  intro x
  have hh := congrArg τ (he (τ x))
  rw [swap, swap, span_conjugate_hodge_action τ hτ, hw, inv] at hh
  exact hh

end
end Q484.Curve
