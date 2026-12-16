import Q484.Curve.StackedMatrixIntertwine

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix Classical
noncomputable section
variable {F D σ : Type*} [Field F] [Algebra ℚ F] [DivisionRing D] [Algebra ℚ D]
  {d t n : ℕ} [Module (F ⊗[ℚ] D) (Fin d → F)]
  [IsScalarTower F (F ⊗[ℚ] D) (Fin d → F)]
  (P : Basis (Fin t) (F ⊗[ℚ] D) (Fin d → F))
  (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))

def freeLieReindex :
    (Fin t → σ → Matrix (Fin n) (Fin n) F) ≃ₗ[F]
      ((Σ _ : σ, Fin n × Fin (t*n)) → F) where
  toFun x j := x (finProdFinEquiv.symm j.2.2).1 j.1 j.2.1 (finProdFinEquiv.symm j.2.2).2
  invFun y u s := Matrix.of fun v w => y ⟨s,v,finProdFinEquiv (u,w)⟩
  left_inv := by intro x; funext u s; ext v w; simp
  right_inv := by
    intro y
    funext j
    obtain ⟨s,v,p⟩ := j
    exact congrArg (fun q => y ⟨s,v,q⟩)
      ((finProdFinEquiv : Fin t × Fin n ≃ Fin (t*n)).apply_symm_apply p)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def freeLieSplit : (Fin d → F) ≃ₗ[F] ((Σ _ : σ, Fin n × Fin (t*n)) → F) :=
  ((P.equivFun.restrictScalars F).trans
    (LinearEquiv.piCongrRight fun _ => W.toLinearEquiv)).trans freeLieReindex

theorem freeLieSplit_intertwine (ρ : D → Matrix (Fin d) (Fin d) F)
    (action : ∀ r x, ρ r *ᵥ x = ((1 : F) ⊗ₜ[ℚ] r) • x)
    (s : σ) (r : D) (p : Fin (t*n)) :
    (Matrix.of fun v k => freeLieSplit P W (Pi.single k 1) ⟨s,v,p⟩) * ρ r =
      W ((1 : F) ⊗ₜ[ℚ] r) s * (Matrix.of fun v k => freeLieSplit P W (Pi.single k 1) ⟨s,v,p⟩) := by
  apply stackedMatrixIntertwine (freeLieSplit P W) (fun v => ⟨s,v,p⟩)
  intro x
  funext v
  rw [action]
  change W (P.equivFun (((1 : F) ⊗ₜ[ℚ] r) • x) (finProdFinEquiv.symm p).1) s v
    (finProdFinEquiv.symm p).2 = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,Pi.mul_apply,Matrix.mul_apply]
  rfl
end
end Q484.Curve
