import Q484.Curve.ProjectedFactor
import Q484.Curve.GenericOrder

namespace Q484.Curve
open Module MvPolynomial

/-- §12.4, Abel–Jacobi case. The maps to the simple factors need only
separate tangent vectors. The coefficient field of each factor's
endomorphisms and its rational point module may vary with the factor. -/
theorem simple_orders_of_low_factors
    {k K σ ρ τ X I : Type*} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] [IsScalarTower ℚ k K] [Fintype ρ] [Fintype τ]
    (P : Matrix ρ τ (MvPolynomial σ k)) {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt P y) = finrank K (columnsAt P t)), columnsAt P y)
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
    (proj : ∀ i, (ρ → k) →ₗ[k] (J i → k))
    (separate : ∀ v, (∀ i, proj i v = 0) → v = 0)
    (stable : ∀ i (s : k ≃ₐ[ℚ] k) v, v ∈ V.map (proj i) → s ∘ v ∈ V.map (proj i))
    (functorial : ∀ i v, algebraMap k K ∘ v ∈ columnsAt P t →
      algebraMap k K ∘ proj i v ∈ Submodule.span K (L i '' (U i : Set (M i))))
    (points support : Finset X) (c : X → ℕ → ρ → k) (multiplicity : X → ℕ)
    (constant : ∀ x ∈ points, c x 0 = 0)
    (differentials : ∀ x ∈ points,
      HasAnnihilatorOrder V (differentialCoeffs (c x)) (multiplicity x))
    (outside : ∀ x ∉ support, multiplicity x = 0)
    (sections : ℕ) (dimension : finrank k (ρ → k) - finrank k V ≤ sections)
    (clifford : 2 * sections + ∑ x ∈ support, multiplicity x ≤ 2 * finrank k (ρ → k)) :
    ∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt P t)
      (fun n i => algebraMap k K (c x n i))) 1 := by
  have inside (v : ρ → k) (hv : v ∈ V) : algebraMap k K ∘ v ∈ columnsAt P t := by
    apply (algebraic_part_test P ht v).mpr
    rw [fixedSpace] at hv
    simpa only [Submodule.mem_iInf] using hv
  have zero (i : I) : V.map (proj i) = ⊥ := by
    apply low_factor_no_algebraic (b i) (A i) (hA i) (L i) (hL i) (indep i)
      (U i) (low i) fixed _ (stable i)
    rintro _ ⟨v, hv, rfl⟩
    exact functorial i v (inside v hv)
  have trivialSpace : V = ⊥ := by
    apply bot_unique
    intro v hv
    apply separate v
    intro i
    have hm : proj i v ∈ V.map (proj i) := ⟨v, hv, rfl⟩
    rw [zero i] at hm
    exact hm
  exact (generic_ideal_orders P ht V fixedSpace points support c multiplicity constant
    differentials outside _ sections dimension clifford).2.2 rfl trivialSpace

end Q484.Curve
