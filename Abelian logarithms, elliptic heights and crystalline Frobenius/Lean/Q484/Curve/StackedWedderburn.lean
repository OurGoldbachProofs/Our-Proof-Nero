import Q484.Rank.TensorPower

namespace Q484.Curve
open Module
open scoped TensorProduct Classical
noncomputable section
variable {L I G : Type*} [Field L] [Algebra ℚ L] [AddCommGroup G]
  (m n e : I → ℕ) (σ : I → Type*)
  {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
  [∀ i, IsScalarTower ℚ (D i) (M i)]
  (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
  (W : ∀ i, (L ⊗[ℚ] D i) ≃ₐ[L] (σ i → Matrix (Fin (n i)) (Fin (n i)) L))
  (H : (L ⊗[ℤ] G) ≃ₗ[L] (∀ i, Fin (e i) → L ⊗[ℚ] M i))

def stackedReindex :
    (∀ i, Fin (e i) → Fin (m i) → σ i → Matrix (Fin (n i)) (Fin (n i)) L) ≃ₗ[L]
    (∀ j : Σ i, σ i, (Fin (e j.1) × Fin (n j.1)) → Fin (m j.1 * n j.1) → L) where
  toFun x j b t := x j.1 b.1 (finProdFinEquiv.symm t).1 j.2 b.2 (finProdFinEquiv.symm t).2
  invFun y i c u s := Matrix.of fun v w => y ⟨i,s⟩ (c,v) (finProdFinEquiv (u,w))
  left_inv := by intro x; funext i c u s; ext v w; simp
  right_inv := by
    intro y
    funext j b t
    exact congrArg (y j b) ((finProdFinEquiv : Fin (m j.1) × Fin (n j.1) ≃ Fin (m j.1 * n j.1)).apply_symm_apply t)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def splitBasisBlock (i : I) :
    (L ⊗[ℚ] M i) ≃ₗ[L] (Fin (m i) → σ i → Matrix (Fin (n i)) (Fin (n i)) L) :=
  (Q484.Rank.tensorPower L ((P i).equivFun.symm.restrictScalars ℚ)).symm.trans
    (LinearEquiv.piCongrRight fun _ => (W i).toLinearEquiv)

theorem splitBasisBlock_one (i : I) (x : M i) (u : Fin (m i)) :
    splitBasisBlock m n σ P W i ((1 : L) ⊗ₜ[ℚ] x) u =
      W i ((1 : L) ⊗ₜ[ℚ] (P i).repr x u) := by
  let T := (P i).equivFun.symm.restrictScalars ℚ
  have he : (Q484.Rank.tensorPower L T).symm ((1 : L) ⊗ₜ[ℚ] x) =
      fun k => (1 : L) ⊗ₜ[ℚ] (P i).equivFun x k := by
    apply (Q484.Rank.tensorPower L T).injective
    rw [LinearEquiv.apply_symm_apply,Q484.Rank.tensorPower_one]
    change _ = (1 : L) ⊗ₜ[ℚ] (P i).equivFun.symm ((P i).equivFun x)
    rw [LinearEquiv.symm_apply_apply]
  unfold splitBasisBlock
  rw [LinearEquiv.trans_apply,he]
  rfl

def stackedWedderburn :
    (L ⊗[ℤ] G) ≃ₗ[L] (∀ j : Σ i, σ i, (Fin (e j.1) × Fin (n j.1)) → Fin (m j.1*n j.1) → L) :=
  (H.trans (LinearEquiv.piCongrRight fun i =>
    LinearEquiv.piCongrRight fun _ => splitBasisBlock m n σ P W i)).trans
      (stackedReindex m n e σ)

theorem stackedWedderburn_coeff (point : ∀ i, Fin (e i) → G → M i)
    (hH : ∀ x i c, H ((1 : L) ⊗ₜ[ℤ] x) i c = (1 : L) ⊗ₜ[ℚ] point i c x)
    (x : G) (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1))
    (u : Fin (m j.1)) (v : Fin (n j.1)) :
    stackedWedderburn m n e σ P W H ((1 : L) ⊗ₜ[ℤ] x) j b (finProdFinEquiv (u,v)) =
      W j.1 ((1 : L) ⊗ₜ[ℚ] (P j.1).repr (point j.1 b.1 x) u) j.2 b.2 v := by
  change splitBasisBlock m n σ P W j.1 (H ((1 : L) ⊗ₜ[ℤ] x) j.1 b.1)
    (finProdFinEquiv.symm (finProdFinEquiv (u,v))).1 j.2 b.2
      (finProdFinEquiv.symm (finProdFinEquiv (u,v))).2 = _
  rw [hH,Equiv.symm_apply_apply,splitBasisBlock_one]

end
end Q484.Curve

