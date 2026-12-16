import Q473Plus.Effect.MarkedMatch
namespace Q473Plus.Effect.Coleman
open Module
open scoped RealInnerProductSpace

variable {A W V : Type*} [AddCommGroup A] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] {n : ℕ}

theorem euclidean_gram (b : Basis (Fin n) ℤ A) (f : A →+ W)
    (emb : LinearIndependent ℝ (fun j => f (b j)))
    (v : A →+ (Fin 4 → V)) (hv : ∀ x, energy (v x) = ‖f x‖ ^ 2) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.det ≠ 0 ∧
      ∀ x y, pairing b G x y = polarForm (v x) (v y) := by
  refine ⟨Matrix.gram ℝ (fun j => f (b j)),
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr emb, ?_⟩
  have exp (x : A) : f x = ∑ j, (b.repr x j : ℝ) • f (b j) := by
    have h := congrArg f (b.sum_repr x)
    simpa only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using h.symm
  intro x y
  have he : polarForm (v x) (v y) = ⟪f x, f y⟫ := by
    unfold polarForm
    rw [← map_add, hv, hv, hv, map_add, norm_add_sq_real]
    ring
  rw [he, exp x, exp y, inner_sum]
  unfold pairing
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right, sum_inner, mul_comm]
  simp only [real_inner_smul_left, Matrix.gram_apply]

end Q473Plus.Effect.Coleman
