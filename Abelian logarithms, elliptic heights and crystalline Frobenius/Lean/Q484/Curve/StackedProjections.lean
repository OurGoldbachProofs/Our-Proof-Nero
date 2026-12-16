import Mathlib
namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section

variable {F L I E : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup E] [Module L E]

private theorem scalarMatrix_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (T : (α → F) ≃ₗ[F] (β → F)) :
    Function.Injective (((LinearMap.toMatrix' T.toLinearMap).map (algebraMap F L)).mulVecLin) := by
  have h : LinearMap.toMatrix' T.symm.toLinearMap * LinearMap.toMatrix' T.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  apply Function.LeftInverse.injective (g :=
    ((LinearMap.toMatrix' T.symm.toLinearMap).map (algebraMap F L)).mulVecLin)
  intro v
  change ((LinearMap.toMatrix' T.symm.toLinearMap).map (algebraMap F L)).mulVec
    (((LinearMap.toMatrix' T.toLinearMap).map (algebraMap F L)).mulVec v) = v
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h]
  simp

variable (n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)] (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (J : E ≃ₗ[L] (∀ i, Fin (e i) → Fin (d i) → L))
    {M : I → Type*} [∀ i, AddCommGroup (M i)]
    (localLog : ∀ i, M i →+ (Fin (d i) → L))

def stackedCoordinates (j : Σ i, σ i) :
    (Fin (d j.1) → L) →ₗ[L] Matrix (Fin (n j.1)) (Fin (a j)) L where
  toFun x := Matrix.of fun v p => ∑ k, algebraMap F L
    (T j.1 (Pi.single k 1) ⟨j.2,v,p⟩) * x k
  map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    ext
    simp only [Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,RingHom.id_apply,
      smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

def stackedProjection (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1)) :
    E →ₗ[L] (Fin (a j) → L) where
  toFun x := stackedCoordinates n d σ a T j (J x j.1 b.1) b.2
  map_add' := by intros; simp only [map_add,Pi.add_apply]; rfl
  map_smul' := by intros; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]; rfl

theorem stackedProjection_sep (x y : E)
    (h : ∀ j b, stackedProjection n d e σ a T J j b x = stackedProjection n d e σ a T J j b y) :
    x = y := by
  apply J.injective
  funext i c
  apply scalarMatrix_injective (L := L) (T i)
  funext z
  obtain ⟨s,v,p⟩ := z
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
  exact congrFun (h ⟨i,s⟩ (c,v)) p

def stackedFactorLog (j : Σ i, σ i) :
    M j.1 →+ Matrix (Fin (n j.1)) (Fin (a j)) L :=
  (stackedCoordinates n d σ a T j).toAddMonoidHom.comp (localLog j.1)

omit [∀ i, Fintype (σ i)] in
theorem stackedProjection_log {G : Type*} [AddCommGroup G] [∀ i, Module ℚ (M i)]
    (H : (ℚ ⊗[ℤ] G) ≃ₗ[ℚ] (∀ i, Fin (e i) → M i))
    (log : G → E)
    (natural : ∀ x i c, J (log x) i c = localLog i (H ((1 : ℚ) ⊗ₜ[ℤ] x) i c))
    (x : G) (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1)) :
    stackedProjection n d e σ a T J j b (log x) =
      stackedFactorLog n d σ a T localLog j (H ((1 : ℚ) ⊗ₜ[ℤ] x) j.1 b.1) b.2 := by
  change stackedCoordinates n d σ a T j (J (log x) j.1 b.1) b.2 = _
  rw [natural]
  rfl
end
end Q484.Curve

