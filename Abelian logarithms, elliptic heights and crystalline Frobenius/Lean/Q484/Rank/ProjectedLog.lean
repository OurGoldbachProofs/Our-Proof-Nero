import Q484.Rank.Projected
import Q484.Rank.Integration

namespace Q484.Rank
open Module

variable {δ : Type*} [Fintype δ]
variable {D M ι ρ K : Type*} [DivisionRing D] [Algebra ℚ D]
  [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
  [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ] [Field K] [CharZero K]


noncomputable def rationalProjection (E : Type*) [Field E] [CharZero E]
    (q : Matrix δ ρ ℚ) : (ρ → E) →ₗ[ℚ] (δ → E) :=
  (q.map (algebraMap ℚ E)).mulVecLin.restrictScalars ℚ

theorem specialized_projected_columns (q : Matrix δ ρ ℚ) (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    {κ : Type*} (u : κ → M) :
    (q.map (MvPolynomial.C (σ := ι × ρ)) *
      polyMatrix A (fun j i => b.repr (u j) i)).map
      (MvPolynomial.aeval (fun z : ι × ρ => L (b z.1) z.2)) =
      Matrix.of (fun r j => ((rationalProjection K q).comp L) (u j) r) := by
  let x := fun z : ι × ρ => L (b z.1) z.2
  let P := polyMatrix A (fun j i => b.repr (u j) i)
  have h : (q.map (MvPolynomial.C (σ := ι × ρ)) * P).map (MvPolynomial.aeval x) =
      q.map (algebraMap ℚ K) * P.map (MvPolynomial.aeval x) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.aeval_C]
  rw [h]
  unfold P x
  rw [specialized_columns b A L hL u]
  rfl

/-- Rational projection of the logarithms after joint independence in the full space. -/
theorem projected_rank_of_joint_independence
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ),
      (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (q : Matrix δ ρ ℚ) (hq : Function.Surjective (rationalProjection ℚ q))
    (U : Submodule ℚ M) :
    finrank K (Submodule.span K (((rationalProjection K q).comp L) '' (U : Set M))) =
      min (finrank ℚ U) (Fintype.card δ) := by
  classical
  let T := (rationalProjection K q).comp L
  apply le_antisymm (log_span_finrank_le U T)
  obtain ⟨F, hF⟩ := projected_division_max_rank D U _ hq
  let G := (rationalProjection ℚ q).comp (F.restrictScalars ℚ)
  let u := fun j => ((finBasis ℚ U j : U) : M)
  have hact : ∀ (d : D) (v : M) (r : ρ),
      (F.restrictScalars ℚ) (d • v) r =
        ∑ s, algebraMap ℚ ℚ (A d r s) * (F.restrictScalars ℚ) v s := by
    intro d v r
    change F (d • v) r = ∑ s, algebraMap ℚ ℚ (A d r s) * F v s
    simp [map_smul, hA]
  have hr := rank_aeval_le (q.map (MvPolynomial.C (σ := ι × ρ)) * polyMatrix A (fun j i => b.repr (u j) i))
    hx (fun z : ι × ρ => F (b z.1) z.2)
  have he := specialized_projected_columns q b A (F.restrictScalars ℚ) hact u
  change (q.map (MvPolynomial.C (σ := ι × ρ)) * polyMatrix A (fun j i => b.repr (u j) i)).map
    (MvPolynomial.aeval (fun z : ι × ρ => F (b z.1) z.2)) = _ at he
  rw [he, specialized_projected_columns q b A L hL u, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols] at hr
  change finrank ℚ (Submodule.span ℚ (Set.range
    (fun j => G (u j)))) ≤
    finrank K (Submodule.span K (Set.range (fun j => T (u j)))) at hr
  rw [log_span_finBasis_eq U G, log_span_finBasis_eq U T] at hr
  have him : Submodule.span ℚ (G '' (U : Set M)) =
      U.map G := by
    change Submodule.span ℚ ((U.map G) : Set (δ → ℚ)) = _
    exact Submodule.span_eq _
  rw [him] at hr
  unfold G at hr
  rw [hF] at hr
  simpa using hr

end Q484.Rank
