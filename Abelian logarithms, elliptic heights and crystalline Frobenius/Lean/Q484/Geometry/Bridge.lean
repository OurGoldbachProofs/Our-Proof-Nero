import Q484.Geometry.UniversalStatement
import Q484.Geometry.AbelianTopology
import Q484.Geometry.DenseMultiple
import Q484.Main.Level

namespace Q484.Geometry
open scoped CategoryTheory.MonObj
open Q484.Main
attribute [local instance] schemePointZariski

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L]
  {A : AbelianVariety K} (E : VectorExtension A) {δ ρ : Type}
  [Fintype δ] [DecidableEq δ]

/-- Choose the small multiple before asking for grids. The assumption
on grids concerns only lifts in the specified small subgroup. -/
theorem independent_at_lift
    (log : E.points →+ (δ → L)) (U : AddSubgroup E.points)
    (cover : ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (surj : ∀ n : ℕ, 0 < n → Function.Surjective (fun y : A.points => n • y))
    (levels : ∀ y ∈ U, A.cyclicDense (E.project (fieldSource K) y) →
      ∃ (τ : ℂ) (M : Matrix δ δ ℂ) (b : δ → ℂ), τ ≠ 0 ∧ HasGridLevels (log y) τ M b)
    (x : E.points) (hx : A.cyclicDense (E.project (fieldSource K) x))
    (j : ρ ↪ δ) :
    AlgebraicIndependent K (log x) ∧ AlgebraicIndependent K (log x ∘ j) ∧
      AlgebraicIndependent ℚ (log x ∘ j) := by
  obtain ⟨n, hn, hu⟩ := cover x
  have hd : A.cyclicDense (E.project (fieldSource K) (n • x)) := by
    rw [map_nsmul]
    exact dense_zmultiples_nsmul _ n hx (A.continuous_nsmul n) (surj n hn)
  obtain ⟨τ, M, b, hτ, hlev⟩ := levels _ hu hd
  apply independent_of_levels K (log x) (n : ℚ) (Nat.cast_ne_zero.mpr hn.ne') j
    (U := M) (b := b) hτ
  have he : log (n • x) = fun i => ((n : ℚ) : L) * log x i := by
    funext i
    simp [map_nsmul, nsmul_eq_mul]
  rwa [he] at hlev

end Q484.Geometry

