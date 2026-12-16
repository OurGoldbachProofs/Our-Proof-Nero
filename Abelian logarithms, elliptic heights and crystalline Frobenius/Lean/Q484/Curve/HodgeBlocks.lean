import Q484.Curve.HodgeConclusion

namespace Q484.Curve
open Module
open scoped TensorProduct ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

variable {I T E : Type*} {n m d g : ℕ} {a : I → ℕ}
    [AddCommGroup T] [Module ℂ T] [AddCommGroup E] [Module ℚ E]
    (π : ∀ s, T →ₗ[ℂ] Matrix (Fin n) (Fin (a s)) ℂ)
    (der : E → Module.End ℂ T)

theorem balanced_allowed {R : Type*} [AddCommGroup R] [Module ℚ R]
    (inc : R →ₗ[ℚ] E)
    (allBlocks : ∀ u, (∀ s, ∃ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ x, π s (der u x) = C * π s x) → u ∈ LinearMap.range inc)
    (small : m*d < g) (hn : 0 < n) (bal : ∀ i, a i * d = g*n) :
    ∀ u, (∀ s, m*n < a s → ∃ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ x, π s (der u x) = C * π s x) → u ∈ LinearMap.range inc := by
  intro u hu
  apply allBlocks u
  intro s
  apply hu s
  by_contra! he
  have h := Nat.mul_le_mul_right d he
  rw [bal s, mul_right_comm m n d] at h
  exact (Nat.mul_lt_mul_of_pos_right small hn).not_ge h

section
variable {A : Type*} [Ring A] [Algebra ℚ A]
  (ρ : A →+* Module.End ℂ T)

def hodgeBlockAlgebra : Subalgebra ℚ A where
  carrier := {u | ∀ s, ∃ C : Matrix (Fin n) (Fin n) ℂ, ∀ x, π s (ρ u x) = C * π s x}
  zero_mem' := fun _ => ⟨0, fun _ => by simp⟩
  one_mem' := fun _ => ⟨1, fun _ => by simp⟩
  add_mem' := by
    intro u v hu hv s
    obtain ⟨C,hC⟩ := hu s
    obtain ⟨D,hD⟩ := hv s
    exact ⟨C+D,fun x => by rw [map_add, LinearMap.add_apply, map_add, hC, hD, Matrix.add_mul]⟩
  mul_mem' := by
    intro u v hu hv s
    obtain ⟨C,hC⟩ := hu s
    obtain ⟨D,hD⟩ := hv s
    exact ⟨C*D,fun x => by rw [map_mul, Module.End.mul_apply, hC, hD, Matrix.mul_assoc]⟩
  algebraMap_mem' := by
    intro q s
    have eq : ρ.comp (algebraMap ℚ A) =
        (algebraMap ℂ (Module.End ℂ T)).comp (algebraMap ℚ ℂ) := Subsingleton.elim _ _
    refine ⟨(algebraMap ℚ ℂ q) • 1,fun x => ?_⟩
    have h := DFunLike.congr_fun eq q
    simp only [RingHom.comp_apply] at h
    rw [h, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, Matrix.smul_mul, Matrix.one_mul, map_smul]

theorem hodgeBlockAlgebra_allowed (small : m*d < g) (hn : 0 < n)
    (bal : ∀ i, a i * d = g*n) :
    ∀ u, (∀ s, m*n < a s → ∃ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ x, π s (ρ u x) = C * π s x) →
      u ∈ LinearMap.range (hodgeBlockAlgebra π ρ).val.toLinearMap :=
  balanced_allowed π ρ (hodgeBlockAlgebra π ρ).val.toLinearMap
    (fun u hu => ⟨⟨u,hu⟩,rfl⟩) small hn bal
end

section
variable (A : Type*) [Ring A] [IsDomain A] [Algebra ℚ A] [FiniteDimensional ℚ A]

private theorem hodgeRightInverse (u : A) (hu : u ≠ 0) : ∃ v : A, u*v = 1 := by
  have inj : Function.Injective (LinearMap.mul ℚ A u) := mul_right_injective₀ hu
  exact (LinearMap.injective_iff_surjective.mp inj) 1

@[instance_reducible]
private def hodgeGroupWithZero : GroupWithZero A := by
  classical
  exact { (inferInstance : Nontrivial A), (inferInstance : MonoidWithZero A) with
    inv := fun u => if h : u = 0 then 0 else (hodgeRightInverse A u h).choose
    mul_inv_cancel := fun u hu => by
      simp only [dite_eq_right hu]
      exact (hodgeRightInverse A u hu).choose_spec
    inv_zero := by simp }

/-- Apply to the subalgebra of block-preserving quasi-endomorphisms
inside a finite-dimensional geometric division algebra. -/
@[instance_reducible]
def hodgeDivisionRing : DivisionRing A where
  __ := (‹Ring A› :)
  __ := hodgeGroupWithZero A
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
end

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def hodgeConjugation (M : Type*) [AddCommGroup M] [Module ℚ M] :
    (ℂ ⊗[ℚ] M) →+ (ℂ ⊗[ℚ] M) :=
  (TensorProduct.map ((starRingEnd ℂ).toAddMonoidHom.toRatLinearMap)
    (LinearMap.id : M →ₗ[ℚ] M)).toAddMonoidHom

theorem hodgeConjugation_tmul (z : ℂ) (x : M) :
    hodgeConjugation M (z ⊗ₜ[ℚ] x) = (conj z) ⊗ₜ[ℚ] x := rfl

variable
  (τ : (ℂ ⊗[ℚ] M) →+ (ℂ ⊗[ℚ] M))
  (hτ : ∀ (z : ℂ) (x : M), τ (z ⊗ₜ[ℚ] x) = (conj z) ⊗ₜ[ℚ] x)

include hτ in
private theorem conjugate_hodge_smul (z : ℂ) (x : ℂ ⊗[ℚ] M) :
    τ (z • x) = conj z • τ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b x => rw [TensorProduct.smul_tmul', smul_eq_mul, hτ, hτ, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]

include hτ in
private theorem conjugate_hodge_action {B : Type*} [DivisionRing B] [Algebra ℚ B]
    [Module B M] [IsScalarTower ℚ B M] (b : B) (x : ℂ ⊗[ℚ] M) :
    τ (hodgeAction B M ((1 : ℂ) ⊗ₜ[ℚ] b) x) =
      hodgeAction B M ((1 : ℂ) ⊗ₜ[ℚ] b) (τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul c x => rw [hodgeAction_tmul, one_smul, hτ, hτ, hodgeAction_tmul, one_smul]

include hτ in
private theorem conjugate_hodge_tensor {B : Type*} [DivisionRing B] [Algebra ℚ B]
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
      conjugate_hodge_smul τ hτ, conjugate_hodge_action τ hτ]

variable {R B : Type*} [DivisionRing R] [DivisionRing B] [Algebra ℚ R] [Algebra ℚ B]
  [Module R M] [IsScalarTower ℚ R M] [Module B M] [IsScalarTower ℚ B M]

theorem hodge_period_natural (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T)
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

theorem hodge_period_standard (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T)
    (split : (ℂ ⊗[ℚ] B) →ₗ[ℂ] (I → Matrix (Fin n) (Fin n) ℂ))
    (h : ∀ (b : B) (x : M) s, π s (period ((1 : ℂ) ⊗ₜ[ℚ] (b • x))) =
      split ((1 : ℂ) ⊗ₜ[ℚ] b) s * π s (period ((1 : ℂ) ⊗ₜ[ℚ] x)))
    (v : ℂ ⊗[ℚ] B) (x : ℂ ⊗[ℚ] M) (s : I) :
    π s (period (hodgeAction B M v x)) = split v s * π s (period x) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, Matrix.add_mul, hv, hw]
  | tmul z b =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Matrix.mul_add, hx, hy]
    | tmul c x =>
      have hz : z ⊗ₜ[ℚ] b = z • ((1 : ℂ) ⊗ₜ[ℚ] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hc (y : M) : c ⊗ₜ[ℚ] y = c • ((1 : ℂ) ⊗ₜ[ℚ] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hodgeAction_tmul, hc, hc, hz]
      simp only [map_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, h]
      exact smul_comm z c _

/-- Compare only the tangent summand. The other summand follows by complex
conjugation of rational homology and needs no independent matrix choice. -/
theorem hodge_matches_blocks
    (inc : R →ₗ[ℚ] E)
    (blocks : ∀ r : R, ∀ s, ∃ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ x, π s (der (inc r) x) = C * π s x)
    (joint : ∀ x y : T, (∀ s, π s x = π s y) → x = y)
    (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (swap : ∀ x, hodgeConjugation M (H x) = (1-H) (hodgeConjugation M x))
    (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T)
    (detect : ∀ x y, period x = period y → H x = H y)
    (natural : ∀ r : R, ∀ x, period (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r) x) =
      der (inc r) (period x))
    (split : (ℂ ⊗[ℚ] B) →ₗ[ℂ] (I → Matrix (Fin n) (Fin n) ℂ))
    (onto : Function.Surjective split)
    (standard : ∀ v x s, π s (period (hodgeAction B M v x)) = split v s * π s (period x))
    (r : R) :
    ∃ v w : ℂ ⊗[ℚ] B,
      H.comp (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r)) = H.comp (hodgeAction B M v) ∧
      (1-H).comp (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r)) = (1-H).comp (hodgeAction B M w) := by
  let τ := hodgeConjugation M
  have hτ : ∀ (z : ℂ) (x : M), τ (z ⊗ₜ[ℚ] x) = (conj z) ⊗ₜ[ℚ] x :=
    hodgeConjugation_tmul
  change ∀ x, τ (H x) = (1-H) (τ x) at swap
  choose C hC using blocks r
  obtain ⟨v,hv⟩ := onto C
  obtain ⟨w,hw⟩ := conjugate_hodge_tensor τ hτ v
  have he (x : ℂ ⊗[ℚ] M) :
      H (hodgeAction R M ((1 : ℂ) ⊗ₜ[ℚ] r) x) = H (hodgeAction B M v x) := by
    apply detect
    apply joint
    intro s
    rw [natural, hC, standard, hv]
  refine ⟨v,w,LinearMap.ext he,?_⟩
  have inv (x : ℂ ⊗[ℚ] M) : τ (τ x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c x => rw [hτ, hτ, starRingEnd_self_apply]
  apply LinearMap.ext
  intro x
  have hh := congrArg τ (he (τ x))
  rw [swap, swap, conjugate_hodge_action τ hτ, hw, inv] at hh
  exact hh

/-- A rational map respecting the tangent projector descends to a complex-linear
map of the tangent space with its prescribed action on rational periods. -/
theorem hodge_period_descent (period : (ℂ ⊗[ℚ] M) →ₗ[ℂ] T)
    (onto : Function.Surjective period) (H : Module.End ℂ (ℂ ⊗[ℚ] M))
    (fiber : ∀ x y, period x = period y ↔ H x = H y)
    (P : Module.End ℚ M) (hP : Commute (P.baseChange ℂ) H) :
    ∃ f : Module.End ℂ T, ∀ x : M,
      f (period ((1 : ℂ) ⊗ₜ[ℚ] x)) = period ((1 : ℂ) ⊗ₜ[ℚ] (P x)) := by
  obtain ⟨s,hs⟩ := period.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨period.comp ((P.baseChange ℂ).comp s),fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.baseChange_tmul]
  apply (fiber _ _).mpr
  have h : H (s (period ((1 : ℂ) ⊗ₜ[ℚ] x))) = H ((1 : ℂ) ⊗ₜ[ℚ] x) :=
    (fiber _ _).mp (LinearMap.congr_fun hs _)
  have c (y : ℂ ⊗[ℚ] M) : H (P.baseChange ℂ y) = P.baseChange ℂ (H y) :=
    LinearMap.congr_fun hP.eq.symm y
  rw [c, c, h]

end
end Q484.Curve
