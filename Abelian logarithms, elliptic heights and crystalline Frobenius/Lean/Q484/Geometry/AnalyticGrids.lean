import Q484.Geometry.AnalyticLog
import Q484.Geometry.Milne
import Q484.Geometry.Quotient
import Q484.Geometry.Adapted

namespace Q484.Geometry
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L]
  [CompleteSpace L] {A : AbelianVariety K} (E : VectorExtension A) {δ ρ : Type}
  [Fintype δ] [DecidableEq δ] [Fintype ρ] [IsUltrametricDist (δ → L)]

theorem abelian_of_analytic_grids (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1)
    (C : E.parameters δ) (D : A.parameters ρ) (j : ρ ↪ δ)
    (h : C.U ≤ E.projection.left ⁻¹ᵁ D.U)
    (hpull : ∀ i, C.coord (j i) = E.projection.left.appLE D.U C.U h (D.coord i))
    (F : (δ → L) × (δ → L) → (δ → L)) (ha : AnalyticAt L F 0) (h0 : F 0 = 0)
    (hd : ∀ z, fderiv L F 0 z = z.1 + z.2)
    (small : ∀ W ∈ 𝓝 (0 : δ → L), ∃ U : AddSubgroup E.points,
      (∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • x ∈ U) ∧
      (∀ x ∈ U, E.parameterValues C x ∈ W) ∧
      (∀ x ∈ U, ∀ y ∈ U, E.parameterValues C (x+y) =
        F (E.parameterValues C x, E.parameterValues C y)))
    (U : AddSubgroup E.points) (hu : ∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U)
    (cover : ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (milne : A.MilneFiniteFlat)
    (levels : ∀ log : E.points →+ (δ → L), E.normalizedLog p C log →
      ∀ y ∈ U, A.cyclicDense (E.project (fieldSource K) y) →
      ∃ (τ : ℂ) (M : Matrix δ δ ℂ) (b : δ → ℂ), τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    ∃ f : A.points →+ (ρ → L), A.normalizedLog p D f ∧
      ∀ y : A.points, A.cyclicDense y → AlgebraicIndependent K (f y) := by
  obtain ⟨f, hf⟩ := logarithm_of_analytic_addition (E.parameterValues C) p hp hc
    integral F ha h0 hd small
  have had := E.adapted_of_pull (L := L) C D j U h hpull hu
  refine abelian_of_small_grids E p C D j f hf ?_ U cover ?_ (levels f hf)
  · intro x
    obtain ⟨n, hn, hx⟩ := cover x
    refine ⟨n, hn, fun m _ => Eventually.of_forall fun k => ?_⟩
    have hmem : (p^k) • ((m*n) • x) ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem (U.nsmul_mem hx m) (p^k)
    exact had ⟨_, hmem⟩
  · intro n hn
    obtain ⟨hf', hflat⟩ := milne n hn
    have := A.finite_flat_onto (A.multiplication n).left
    exact A.multiplication_surjective n

end Q484.Geometry
