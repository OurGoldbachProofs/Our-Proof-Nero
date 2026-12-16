import Q484.Geometry.Lift
import Q484.Geometry.Bridge
import Q484.Geometry.Descend
import Q484.Geometry.ProjectLimit

namespace Q484.Geometry
open scoped CategoryTheory.MonObj
open Filter Q484.Main CategoryTheory

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L]
  {A : AbelianVariety K} (E : VectorExtension A) {δ ρ : Type}
  [Fintype δ] [DecidableEq δ] [Fintype ρ]

/-- Adapted parameters need agree only eventually along contracting rays.
The hypotheses on small grids and the normalized logarithm upstairs
remain to be supplied by the arithmetic and local constructions. -/
theorem abelian_of_small_grids (p : ℕ) (C : E.parameters δ) (D : A.parameters ρ)
    (j : ρ ↪ δ) (log : E.points →+ (δ → L)) (hnorm : E.normalizedLog p C log)
    (adapted : ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m →
      ∀ᶠ k : ℕ in atTop, (E.parameterValues (L := L) C ((p^k) • ((m*n) • x))) ∘ j =
        A.parameterValues D (E.project (fieldSource K) ((p^k) • ((m*n) • x))))
    (U : AddSubgroup E.points)
    (cover : ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)
    (surj : ∀ n : ℕ, 0 < n → Function.Surjective (fun y : A.points => n • y))
    (levels : ∀ y ∈ U, A.cyclicDense (E.project (fieldSource K) y) →
      ∃ (τ : ℂ) (M : Matrix δ δ ℂ) (b : δ → ℂ), τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    ∃ f : A.points →+ (ρ → L), A.normalizedLog p D f ∧
      ∀ y : A.points, A.cyclicDense y → AlgebraicIndependent K (f y) := by
  let π := E.project (fieldSource K)
  have hπ : Function.Surjective π := E.project_surjective (𝟙 _)
  let g : E.points →+ (ρ → L) := {
    toFun := fun x => log x ∘ j
    map_zero' := by funext i; simp
    map_add' := by intro x y; funext i; simp }
  have h : ∀ x, ParameterLimit (K := L) p (A.parameterValues D) (π x) (g x) :=
    fun x => parameterLimit_project p π j (E.parameterValues C) (A.parameterValues D)
      adapted x (log x) (hnorm x)
  obtain ⟨f, hf, hlim⟩ := parameterLimit_descend p π hπ g (A.parameterValues D) h
  refine ⟨f, hlim, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hπ y
  rw [hf]
  exact (independent_at_lift E log U cover surj levels x hy j).2.1

end Q484.Geometry
