import Q484.Curve.StackedJet
namespace Q484.Curve
open Module
open scoped Classical TensorProduct

def splitThresholdReindex (m a : ℕ) :
    (Fin (min m a) ⊕ Fin (a - min m a)) ≃ Fin a :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (min_le_right m a)))

theorem splitThresholdRank {K α β γ : Type*} [Field K] (e : α ≃ β) (f : γ → β → K) :
    finrank K (curveStack e f) = finrank K (Submodule.span K (Set.range f)) := by
  let T : (β → K) ≃ₗ[K] (α → K) :=
    { toFun := fun x i => x (e i)
      invFun := fun y j => y (e.symm j)
      left_inv := by intro x; funext i; simp
      right_inv := by intro y; funext i; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : (Submodule.span K (Set.range f)).map T.toLinearMap = curveStack e f := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← h]
  exact (Submodule.equivMapOfInjective T.toLinearMap T.injective _).finrank_eq.symm

theorem splitThresholdDimension {F σ : Type*} [Field F] [Fintype σ]
    {d n : ℕ} (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s, Fin n × Fin (a s)) → F)) :
    d = ∑ s, n * a s := by
  simpa [Module.finrank_pi,Fintype.card_sigma] using T.finrank_eq

theorem splitThresholdTotal {F I : Type*} [Field F] [Fintype I]
    {g : ℕ} (d e : I → ℕ)
    (J : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F)) :
    g = ∑ i, e i * d i := by
  have h := J.finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi_fintype] at h
  simpa [Module.finrank_pi_fintype,Module.finrank_pi] using h

theorem splitThresholdAlgebra {F D σ : Type*} [Field F] [Algebra ℚ F]
    [DivisionRing D] [Algebra ℚ D] [Fintype σ] {n : ℕ}
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    finrank ℚ D = Fintype.card σ * n ^ 2 := by
  have h := W.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype] at h
  have hm : finrank F (Matrix (Fin n) (Fin n) F) = n * n := by
    change finrank F (Fin n → Fin n → F) = _
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  simpa [sq,hm] using h
end Q484.Curve


