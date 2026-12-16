import Q484.Curve.AlgebraicPart

namespace Q484.Curve

open Module MvPolynomial

variable {k K σ ρ ι : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
  [Fintype ρ] [Fintype ι]

/-- §12.4. Genericity of the parameters of the logarithm matrix supplies
both the maximum rank and the algebraic-vector comparison. -/
theorem generic_ideal_orders {X : Type*} (M : Matrix ρ ι (MvPolynomial σ k))
    {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M t)), columnsAt M y)
    (points support : Finset X) (c : X → ℕ → ρ → k) (multiplicity : X → ℕ)
    (constant : ∀ x ∈ points, c x 0 = 0)
    (differentials : ∀ x ∈ points,
      HasAnnihilatorOrder V (differentialCoeffs (c x)) (multiplicity x))
    (outside : ∀ x ∉ support, multiplicity x = 0)
    (genus sections : ℕ) (dimension : finrank k (ρ → k) - finrank k V ≤ sections)
    (clifford : 2 * sections + ∑ x ∈ support, multiplicity x ≤ 2 * genus) :
    (∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
      (fun n i => algebraMap k K (c x n i))) (multiplicity x + 1)) ∧
    (∑ x ∈ points, ((multiplicity x + 1) - 1)) ≤
      2 * genus - 2 * (finrank k (ρ → k) - finrank k V) ∧
    (genus = finrank k (ρ → k) → V = ⊥ → ∀ x ∈ points,
      ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
        (fun n i => algebraMap k K (c x n i))) 1) := by
  let embed : (ρ → k) →+ (ρ → K) :=
    { toFun := fun v i => algebraMap k K (v i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have bound : ∀ y : σ → k, finrank k (columnsAt M y) ≤ finrank K (columnsAt M t) := by
    intro y
    have h := (generic_rank_test M ht _).mp le_rfl y
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at h
    exact h
  refine algebraic_ideal_orders V (columnsAt M t) embed (fun y : σ → k => columnsAt M y)
    bound fixedSpace ?_ points support c multiplicity constant differentials outside
    genus sections dimension clifford
  intro v
  rw [augmented_le_iff, maximal_columns_test _ _ _ bound]
  exact algebraic_part_test M ht v

end Q484.Curve
