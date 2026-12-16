import Q484.Geometry.LocalChart
import Q484.Geometry.Isogeny

namespace Q484.Geometry
open scoped CategoryTheory.MonObj
open Q484.Main CategoryTheory

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L]
  {A : AbelianVariety K} (E : VectorExtension A) {δ ρ : Type}
  [Fintype δ] [DecidableEq δ] [Fintype ρ] {G : Type*} [AddCommGroup G]

/-- Reduction to the local chart, Milne's multiplication isogeny, and
the grid construction on local points. The logarithm in the grid input
is only the local homomorphism. -/
theorem abelian_of_chart_and_grids (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (C : E.parameters δ) (D : A.parameters ρ) (j : ρ ↪ δ)
    (i : E.points →+ G) (t : G → δ → L)
    (hbase : ∀ x, t (i x) = E.parameterValues C x)
    (U : AddSubgroup E.points) (exp : (δ → L) → G) (log : U →+ (δ → L))
    (cover : ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (hinv : ∀ y : U, exp (log y) = i y)
    (hd : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L (δ → L)) 0)
    (hz : t (exp 0) = 0)
    (adapted : ∀ y : U, (E.parameterValues (L := L) C y) ∘ j =
        A.parameterValues D (E.project (fieldSource K) y))
    (isog : ∀ n : ℕ, 0 < n → AlgebraicGeometry.LocallyOfFiniteType (A.multiplication n).left ∧
      AlgebraicGeometry.Surjective (A.multiplication n).left)
    (levels : ∀ y : U, A.cyclicDense (E.project (fieldSource K) y) →
      ∃ (τ : ℂ) (M : Matrix δ δ ℂ) (b : δ → ℂ), τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    ∃ f : A.points →+ (ρ → L), A.normalizedLog p D f ∧
      ∀ y : A.points, A.cyclicDense y → AlgebraicIndependent K (f y) := by
  have hnorm := logarithm_from_local_chart E p hp hc C i t hbase U exp log cover hinv hd hz
  refine abelian_of_small_grids E p C D j _ hnorm ?_ U cover ?_ ?_
  · intro x
    obtain ⟨n, hn, hu⟩ := cover x
    refine ⟨n, hn, fun m _ => Filter.Eventually.of_forall fun k => ?_⟩
    have hmem : (p^k) • ((m*n) • x) ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem (U.nsmul_mem hu m) (p^k)
    exact adapted ⟨_, hmem⟩
  · intro n hn
    obtain ⟨hf, hs⟩ := isog n hn
    exact A.multiplication_surjective n
  · intro y hy h
    have he : globalLog U log cover y = log ⟨y, hy⟩ :=
      globalLog_apply_subgroup U log cover ⟨y, hy⟩
    rw [he]
    exact levels ⟨y, hy⟩ h

end Q484.Geometry

