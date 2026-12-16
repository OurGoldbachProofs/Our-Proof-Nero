import Q484.Curve.StableIntersection
import Q484.Curve.FactorOrder

namespace Q484.Curve
open Module MvPolynomial

/-- Rational basis coefficients of the tangent space of the cyclic closure. -/
noncomputable def rationalLieMatrix (k : Type*) [Field k] [CharZero k]
    {ρ τ σ : Type*} [Fintype σ] (B : ρ → τ → σ → ℚ) :
    Matrix ρ τ (MvPolynomial σ k) :=
  Matrix.of fun i j => ∑ a, C (algebraMap ℚ k (B i j a)) * X a

theorem rational_lie_transport {k ρ τ σ : Type*} [Field k] [CharZero k]
    [Fintype σ] (B : ρ → τ → σ → ℚ) (s : k ≃ₐ[ℚ] k) (y : σ → k) :
    ∃ z : σ → k, ∀ i j, s (aeval z (rationalLieMatrix k B i j)) =
      aeval y (rationalLieMatrix k B i j) := by
  refine ⟨s.symm ∘ y, ?_⟩
  intro i j
  simp [rationalLieMatrix, map_sum, map_mul, AlgEquiv.commutes]

/-- §12.4. Both the Lie parametrization and the projection matrices are
given over the rationals, so no stability hypotheses are needed. -/
theorem simple_orders_of_rational_factors
    {k K σ ρ τ X I : Type*} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] [IsScalarTower ℚ k K] [Fintype ρ] [Fintype τ]
    [Fintype σ] (B : ρ → τ → σ → ℚ) {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt (rationalLieMatrix k B) y) = finrank K (columnsAt (rationalLieMatrix k B) t)), columnsAt (rationalLieMatrix k B) y)
    (fixed : ∀ z : k, (∀ s : k ≃ₐ[ℚ] k, s z = z) → ∃ q : ℚ, algebraMap ℚ k q = z)
    (D M ι J : I → Type*) [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)] [∀ i, FiniteDimensional ℚ (M i)]
    [∀ i, Fintype (ι i)] [∀ i, Fintype (J i)]
    [∀ i, Module (D i) (J i → ℚ)] [∀ i, IsScalarTower ℚ (D i) (J i → ℚ)]
    (b : ∀ i, Basis (ι i) (D i) (M i)) (A : ∀ i, D i → Matrix (J i) (J i) ℚ)
    (hA : ∀ i (d : D i) (v : J i → ℚ) (r : J i), (d • v) r = ∑ s, A i d r s * v s)
    (L : ∀ i, M i →ₗ[ℚ] (J i → K))
    (hL : ∀ i (d : D i) (v : M i) (r : J i),
      L i (d • v) r = ∑ s, algebraMap ℚ K (A i d r s) * L i v s)
    (indep : ∀ i, AlgebraicIndependent ℚ (fun z : ι i × J i => L i (b i z.1) z.2))
    (U : ∀ i, Submodule ℚ (M i)) (low : ∀ i, finrank ℚ (U i) < Fintype.card (J i))
    (Q : ∀ i, Matrix (J i) ρ ℚ)
    (separate : ∀ v, (∀ i, ((Q i).map (algebraMap ℚ k)).mulVec v = 0) → v = 0)
    (functorial : ∀ i v, algebraMap k K ∘ v ∈ columnsAt (rationalLieMatrix k B) t →
      algebraMap k K ∘ ((Q i).map (algebraMap ℚ k)).mulVec v ∈ Submodule.span K (L i '' (U i : Set (M i))))
    (points support : Finset X) (c : X → ℕ → ρ → k) (multiplicity : X → ℕ)
    (constant : ∀ x ∈ points, c x 0 = 0)
    (differentials : ∀ x ∈ points,
      HasAnnihilatorOrder V (differentialCoeffs (c x)) (multiplicity x))
    (outside : ∀ x ∉ support, multiplicity x = 0)
    (sections : ℕ) (dimension : finrank k (ρ → k) - finrank k V ≤ sections)
    (clifford : 2 * sections + ∑ x ∈ support, multiplicity x ≤ 2 * finrank k (ρ → k)) :
    ∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt (rationalLieMatrix k B) t)
      (fun n i => algebraMap k K (c x n i))) 1 := by
  refine simple_orders_of_low_factors (rationalLieMatrix k B) ht V fixedSpace fixed
    D M ι J b A hA L hL indep U low (fun i => ((Q i).map (algebraMap ℚ k)).mulVecLin)
    separate ?_ functorial points support c multiplicity constant differentials outside
    sections dimension clifford
  intro i
  refine projected_stable_of_conjugate_columns (rationalLieMatrix k B) t V fixedSpace
    (rational_lie_transport B) _ ?_
  intro s v
  funext j
  change ((Q i).map (algebraMap ℚ k)).mulVec (s ∘ v) j =
    s (((Q i).map (algebraMap ℚ k)).mulVec v j)
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, AlgEquiv.commutes]

end Q484.Curve
