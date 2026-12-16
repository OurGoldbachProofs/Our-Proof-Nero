import Q484.Rank.StructuralRank
import Q484.Rank.HullDescent
import Q484.Rank.Upper

namespace Q484.Rank
open MvPolynomial Submodule
noncomputable section

variable {E ρ J σ : Type*} [Field E] [Fintype ρ] [Fintype J] [Fintype σ]

/-- The maximal rank is attained at a generic linear combination, including
the case when the coefficient matrices do not form a basis. -/
theorem structuralRank_specialization (k : Type*) [Field k] [Infinite k] [Algebra k E]
    (Y : Matrix ρ J E) (T : σ → ρ × J → k) (x : σ → E)
    (hx : AlgebraicIndependent k x)
    (hy : ∀ i j, Y i j = ∑ s, algebraMap k E (T s (i,j)) * x s) :
    structuralRank k Y = Y.rank ∧ Y.rank = matrixSpaceRank k (span k (Set.range T)) := by
  have hm : (structuralPolynomial k T).map (aeval x) = Y := by
    ext i j
    simp only [structuralPolynomial, Matrix.map_apply, Matrix.of_apply, map_sum,
      map_mul, aeval_C, aeval_X, hy]
  have hr := matrixSpaceRank_span k T x hx
  rw [hm] at hr
  refine ⟨?_, hr.symm⟩
  unfold structuralRank
  rw [matrixHull_eq_span k _ x T hx.linearIndependent (fun ij => hy ij.1 ij.2)]
  exact hr

private theorem matrixSpaceRank_span_extend (K : Type) [Field K] [CharZero K]
    (T : σ → ρ × J → ℚ) :
    matrixSpaceRank K (span K (Set.range (fun s => algebraMap ℚ K ∘ T s))) =
      matrixSpaceRank ℚ (span ℚ (Set.range T)) := by
  let f := IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  let x := fun i : σ => f (X i)
  have hx : AlgebraicIndependent K x := by
    have he : (aeval x : MvPolynomial σ K →ₐ[K] FractionRing (MvPolynomial σ K)) = f := by
      ext i
      simp [x]
    change Function.Injective (aeval x : MvPolynomial σ K →ₐ[K] FractionRing (MvPolynomial σ K))
    rw [he]
    exact IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have hq : AlgebraicIndependent ℚ x :=
    hx.restrictScalars (algebraMap ℚ K).injective
  rw [matrixSpaceRank_span K _ x hx, matrixSpaceRank_span ℚ T x hq]
  congr 1
  ext i j
  simp only [structuralPolynomial, Matrix.map_apply, Matrix.of_apply, map_sum,
    map_mul, aeval_C, aeval_X, Function.comp_apply,
    ← IsScalarTower.algebraMap_apply ℚ K (FractionRing (MvPolynomial σ K))]

theorem matrixSpaceRank_extend (K : Type) [Field K] [CharZero K]
    (V : Submodule ℚ (ρ × J → ℚ)) :
    matrixSpaceRank K (span K ((fun v : ρ × J → ℚ => algebraMap ℚ K ∘ v) ''
      (V : Set (ρ × J → ℚ)))) = matrixSpaceRank ℚ V := by
  let T := fun i => (Module.finBasis ℚ V i).val
  let L : (ρ × J → ℚ) →ₗ[ℚ] (ρ × J → K) :=
    LinearMap.pi fun i => (Algebra.linearMap ℚ K).comp (LinearMap.proj i)
  have hk : span K (Set.range (fun s => algebraMap ℚ K ∘ T s)) =
      span K ((fun v : ρ × J → ℚ => algebraMap ℚ K ∘ v) '' (V : Set (ρ × J → ℚ))) :=
    log_span_finBasis_eq V L
  have hq : span ℚ (Set.range T) = V := by
    have h := log_span_finBasis_eq V (LinearMap.id : (ρ × J → ℚ) →ₗ[ℚ] (ρ × J → ℚ))
    simpa [T] using h
  exact (congrArg (matrixSpaceRank K) hk.symm).trans
    ((matrixSpaceRank_span_extend K T).trans (congrArg (matrixSpaceRank ℚ) hq))

theorem rational_structuralRank_conjugates (K : Type) [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [CharZero E] [Algebra K E]
    (Y : Matrix ρ J E) (T : σ → ρ × J → K) (x : σ → E)
    (hx : AlgebraicIndependent K x)
    (hy : ∀ i j, Y i j = ∑ s, algebraMap K E (T s (i,j)) * x s) :
    structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (span K (Set.range T))) := by
  have he := matrixHull_eq_span K (fun ij : ρ × J => Y ij.1 ij.2)
    x T hx.linearIndependent (fun ij => hy ij.1 ij.2)
  rw [← he, conjugateSpan_matrixHull, matrixSpaceRank_extend]
  rfl

end
end Q484.Rank
