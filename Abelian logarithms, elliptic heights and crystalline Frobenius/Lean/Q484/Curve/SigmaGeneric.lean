import Q484.Curve.AugmentedTangent
import Q484.Curve.SigmaRows

namespace Q484.Curve
open Module MvPolynomial

variable {k K F σ ρ ι : Type*} [Field k] [Infinite k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [Fintype ρ] [Fintype ι]

/-- The generic and specialized points can lie in unrelated extensions. -/
theorem sigma_generic_rank_le (M : Matrix ρ ι (MvPolynomial σ k))
    {x : σ → K} (hx : AlgebraicIndependent k x) (y : σ → F) :
    (M.map (aeval y)).rank ≤ (M.map (aeval x)).rank := by
  rw [← Nat.lt_succ_iff, rank_lt_iff_compression]
  exact compression_specialize M y _ ((compression_generic_iff M hx _).mp
    ((rank_lt_iff_compression _ _).mp (Nat.lt_succ_self _)))

/-- Append the output row as a column to the transpose of the stacked
input. At full row rank no room remains for an additional dimension. -/
theorem sigma_generic_mem (M : Matrix ρ ι (MvPolynomial σ k)) (z : ρ → MvPolynomial σ k)
    {x : σ → K} (hx : AlgebraicIndependent k x)
    (hz : (fun i => aeval x (z i)) ∈ columnsAt M x)
    (y : σ → F) (w : ι → ρ → F) (v : ρ → F)
    (hw : ∀ i j, aeval y (M i j) = w j i)
    (hv : ∀ i, aeval y (z i) = v i)
    (hi : LinearIndependent F w) :
    v ∈ Submodule.span F (Set.range w) := by
  let N : Matrix ρ (Option ι) (MvPolynomial σ k) :=
    Matrix.of fun i j => Option.elim j (z i) (M i)
  have upper : columnsAt N x ≤ columnsAt M x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | none => exact hz
    | some j => exact Submodule.subset_span ⟨j,rfl⟩
  have lower : Submodule.span F (Set.range w) ⊔ Submodule.span F {v} ≤ columnsAt N y := by
    refine sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨j,rfl⟩
      exact ⟨some j,funext fun i => hw i j⟩
    · intro t ht
      rw [Set.mem_singleton_iff.mp ht]
      exact ⟨none,funext hv⟩
  have h := sigma_generic_rank_le N hx y
  have bound := (M.map (aeval x)).rank_le_card_width
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at h
  rw [Matrix.rank_eq_finrank_span_cols] at bound
  rw [← augmented_le_iff, finrank_span_eq_card hi]
  exact (Submodule.finrank_mono lower).trans
    (h.trans ((Submodule.finrank_mono upper).trans bound))

variable {T E : Type*} [AddCommGroup T] [Module ℂ T] {m n a : ℕ}

/-- Section 12.5. The matrix and output forms have coefficients in the
same algebraic field. The single generic containment is checked in K,
and the full-rank test is obtained for every complex tuple. -/
theorem sigma_generic_test [Algebra k ℂ]
    (p : T →ₗ[ℂ] Matrix (Fin n) (Fin a) ℂ)
    (D : E → T →ₗ[ℂ] T) (u : Fin m → E)
    (M : Matrix (Fin a) (Fin m × Fin n) (MvPolynomial σ k))
    (z : Fin n → Fin a → MvPolynomial σ k)
    {x : σ → K} (hx : AlgebraicIndependent k x)
    (hz : ∀ r, (fun i => aeval x (z r i)) ∈ columnsAt M x)
    (param : ∀ v : Fin m → T, ∃ y : σ → ℂ,
      (∀ i j, aeval y (M i j) = sigmaStack p v j i) ∧
      ∀ r i, aeval y (z r i) = p (∑ j, D (u j) (v j)) r i) :
    ∀ v : Fin m → T, LinearIndependent ℂ (fun i => sigmaStack p v i) →
      ∀ r, p (∑ j, D (u j) (v j)) r ∈
        Submodule.span ℂ (Set.range fun i => sigmaStack p v i) := by
  intro v hi r
  obtain ⟨y,hw,hv⟩ := param v
  exact sigma_generic_mem M (z r) hx (hz r) y _ _ hw (hv r) hi

end Q484.Curve
