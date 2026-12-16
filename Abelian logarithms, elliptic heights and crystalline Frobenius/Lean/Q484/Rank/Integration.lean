import Q484.Rank.Poly
import Q484.Rank.Upper
import Q484.Rank.Matrix
import Q484.Rank.Division

namespace Q484.Rank
open Module

variable {D M ι ρ K : Type*} [DivisionRing D] [Algebra ℚ D]
  [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
  [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ] [Field K] [CharZero K]

theorem specialized_columns (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    {κ : Type*} (u : κ → M) :
    (polyMatrix A (fun j i => b.repr (u j) i)).map
      (MvPolynomial.aeval (fun z : ι × ρ => L (b z.1) z.2)) =
      Matrix.of (fun r j => L (u j) r) := by
  rw [aeval_polyMatrix]
  ext r j
  simp only [Matrix.of_apply]
  conv_rhs => rw [← b.sum_repr (u j)]
  simp only [map_sum, Finset.sum_apply, hL]

/-- §11. The basis consists of rational points up to isogeny. The geometric
input is independence of their joint logarithms, obtained from density and
Theorem 1.1. The two action formulas are differentiation and functoriality. -/
theorem rank_of_joint_independence
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ),
      (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (U : Submodule ℚ M) :
    finrank K (Submodule.span K (L '' (U : Set M))) =
      min (finrank ℚ U) (Fintype.card ρ) := by
  classical
  apply le_antisymm (log_span_finrank_le U L)
  obtain ⟨F, hF⟩ := division_max_rank D (ρ → ℚ) U
  let u := fun j => ((finBasis ℚ U j : U) : M)
  have hact : ∀ (d : D) (v : M) (r : ρ),
      (F.restrictScalars ℚ) (d • v) r =
        ∑ s, algebraMap ℚ ℚ (A d r s) * (F.restrictScalars ℚ) v s := by
    intro d v r
    change F (d • v) r = ∑ s, algebraMap ℚ ℚ (A d r s) * F v s
    simp [map_smul, hA]
  have hr := rank_aeval_le (polyMatrix A (fun j i => b.repr (u j) i))
    hx (fun z : ι × ρ => F (b z.1) z.2)
  have he := specialized_columns b A (F.restrictScalars ℚ) hact u
  change (polyMatrix A (fun j i => b.repr (u j) i)).map
    (MvPolynomial.aeval (fun z : ι × ρ => F (b z.1) z.2)) = _ at he
  rw [he, specialized_columns b A L hL u, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols] at hr
  change finrank ℚ (Submodule.span ℚ (Set.range
    (fun j => (F.restrictScalars ℚ) (u j)))) ≤
    finrank K (Submodule.span K (Set.range (fun j => L (u j)))) at hr
  rw [log_span_finBasis_eq U (F.restrictScalars ℚ), log_span_finBasis_eq U L] at hr
  have him : Submodule.span ℚ ((F.restrictScalars ℚ) '' (U : Set M)) =
      U.map (F.restrictScalars ℚ) := by
    change Submodule.span ℚ ((U.map (F.restrictScalars ℚ)) : Set (ρ → ℚ)) = _
    exact Submodule.span_eq _
  rw [him, hF] at hr
  simpa using hr

end Q484.Rank
