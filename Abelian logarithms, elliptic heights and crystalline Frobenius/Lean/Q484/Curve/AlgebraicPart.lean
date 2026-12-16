import Q484.Curve.Generic
import Q484.Curve.AlgebraicOrder
import Q484.Curve.CommonZeros

namespace Q484.Curve
open Module MvPolynomial

variable {k K σ ρ ι : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
  [Fintype ρ] [Fintype ι]

def columnsAt (M : Matrix ρ ι (MvPolynomial σ k)) (x : σ → K) :=
  Submodule.span K (Set.range (fun j i => aeval x (M i j)))

private noncomputable def appended (M : Matrix ρ ι (MvPolynomial σ k)) (v : ρ → k) :
    Matrix ρ (Option ι) (MvPolynomial σ k) :=
  Matrix.of fun i j => Option.elim j (C (v i)) (M i)

private theorem appended_rank (M : Matrix ρ ι (MvPolynomial σ k)) (v : ρ → k)
    (x : σ → K) :
    ((appended M v).map (aeval x)).rank =
      finrank K (columnsAt M x ⊔ Submodule.span K {fun i => algebraMap k K (v i)} :
        Submodule K (ρ → K)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun U : Submodule K (ρ → K) => finrank K U)
  unfold columnsAt
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    cases j with
    | none =>
      apply Submodule.mem_sup_right
      apply Submodule.subset_span
      exact Set.mem_singleton_iff.mpr (funext fun i => by simp [appended, Matrix.col])
    | some j => exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
  · refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j,rfl⟩
      exact ⟨some j, rfl⟩
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨none, funext fun i => by simp [appended, Matrix.col]⟩

theorem algebraic_part_test (M : Matrix ρ ι (MvPolynomial σ k))
    {x : σ → K} (hx : AlgebraicIndependent k x) (v : ρ → k) :
    (fun i => algebraMap k K (v i)) ∈ columnsAt M x ↔
    ∀ y : σ → k, finrank k (columnsAt M y) = finrank K (columnsAt M x) →
      v ∈ columnsAt M y := by
  have bound : ∀ y : σ → k, finrank k (columnsAt M y) ≤ finrank K (columnsAt M x) := by
    intro y
    have h := (generic_rank_test M hx _).mp le_rfl y
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at h
    exact h
  rw [← augmented_le_iff, ← maximal_columns_test _ _ _ bound, ← appended_rank,
    generic_rank_test _ hx]
  exact forall_congr' fun y => by rw [appended_rank]; simp

end Q484.Curve
