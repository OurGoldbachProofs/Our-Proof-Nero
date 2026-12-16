import Q484.Curve.SigmaSimple
import Q484.Curve.SigmaGeneric
import Q484.Curve.SimpleVertical

namespace Q484.Curve
open Module MvPolynomial

theorem saturation_by_generic_tangents
    {A K V : Type*} [AddCommGroup A] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (Γ : AddSubgroup A) (L : A →+ V)
    {R D M : Type*} [DivisionRing R] [DivisionRing D]
    [Algebra ℚ R] [FiniteDimensional ℚ R]
    [AddCommGroup M] [Module R M] [Module D M] [FiniteDimensional R M]
    [Module ℚ M] [IsScalarTower ℚ R M] [FiniteDimensional ℚ M]
    {m d g n : ℕ}
    (hr : finrank ℚ (Submodule.span ℚ (Rank.rationalTensor A '' (Γ : Set A))) = m*d)
    {B E : Type*} [AddCommGroup B] [Module ℚ B] [AddCommGroup E] [Module ℚ E] (b : Fin m → B)
    (action : E →ₗ[ℚ] B →ₗ[ℚ] TensorProduct ℤ ℚ A) (inc : R →ₗ[ℚ] E)
    (G : A → Submodule ℚ ((Fin m → B) × TensorProduct ℤ ℚ A))
    (lift : ∀ x ∈ logPreimage Γ L K, (b, Rank.rationalTensor A x) ∈ G x)
    (onto : ∀ x ∈ logPreimage Γ L K, ∀ y, ∃ w, (y,w) ∈ G x)
    {k σ ρ J : Type*} [Field k] [Infinite k] [Algebra k K] [Algebra k ℂ] [Fintype ρ] [Fintype J]
    (base : Matrix ρ J (MvPolynomial σ k)) {z : σ → K} (hz : AlgebraicIndependent k z)
    (dim : Fintype.card ρ = g) (generators : Fintype.card J = m*d)
    (vertical : ∀ x ∈ logPreimage Γ L K, ∃ (q : ℕ)
      (N : Matrix ρ (Option J) (MvPolynomial (Fin q) k)) (u : Fin q → K)
      (tangent : Submodule k ((σ → k) × (ρ → k))) (U : Submodule k (ρ → k)),
      AlgebraicIndependent k u ∧
      (∀ i j, aeval u (N i (some j)) = aeval z (base i j)) ∧
      (fun i => aeval u (N i none)) ∈ columnsAt base z ∧
      (∀ y, ∃ w, (y,w) ∈ tangent) ∧
      (∀ w ∈ U, ((0 : σ → k),w) ∈ tangent) ∧
      (∀ y w, (y,w) ∈ tangent → ∃ v : Fin q → k,
        (∀ i j, aeval v (N i (some j)) = aeval y (base i j)) ∧
        ∀ i, aeval v (N i none) = w i) ∧
      (U = ⊥ ∨ U = ⊤) ∧
      (U = ⊥ → ∀ w, (0,w) ∈ G x → ∃ n : ℕ, 0 < n ∧ n • w = 0))
    (restrict : ∀ x ∈ logPreimage Γ L K, ∀ φ : (Fin m → B) →ₗ[ℚ] TensorProduct ℤ ℚ A,
      (∀ y w, (y,w) ∈ G x ↔ φ y = w) →
      ∀ i : Fin m, ∃ u : E, ∀ z : B, action u z = φ (Pi.single i z))
    (hd : 0 < d) (hm : d ∣ finrank ℚ R)
    (hsmall : m*d < g) (hsize : finrank ℚ M = 2*g)
    {I : Type*} [Nonempty I] (a : I → ℕ) (c : I → I)
    (hn : 0 < n) (hp : ∀ i, (a i + a (c i))*d = 2*g*n)
    {T : Type*} [AddCommGroup T] [Module ℂ T]
    (π : ∀ s, T →ₗ[ℂ] Matrix (Fin n) (Fin (a s)) ℂ)
    (der : E → T →ₗ[ℂ] T)
    (hπ : ∀ s, Function.Surjective (π s))
    (allowed : ∀ u, (∀ s, m*n < a s → ∃ C : Matrix (Fin n) (Fin n) ℂ,
      ∀ x, π s (der u x) = C * π s x) → u ∈ LinearMap.range inc)
    (test : ∀ u : Fin m → E, ∀ x ∈ logPreimage Γ L K,
      ∑ i, action (u i) (b i) = Rank.rationalTensor A x → ∀ s, m*n < a s →
      ∃ (N : Matrix (Fin (a s)) (Fin m × Fin n) (MvPolynomial σ k))
        (output : Fin n → Fin (a s) → MvPolynomial σ k),
        (∀ r, (fun i => aeval z (output r i)) ∈ columnsAt N z) ∧
        ∀ v : Fin m → T, ∃ y : σ → ℂ,
          (∀ i j, aeval y (N i j) = sigmaStack (π s) v j i) ∧
          ∀ r i, aeval y (output r i) = π s (∑ j, der (u j) (v j)) r i)
    (p : ∀ i, M →+ (Fin n → Fin (a i) → ℂ))
    (act : ∀ i (u : R) (x : M) (j : Fin n), ∃ w : Fin n → ℂ,
      p i (u • x) j = ∑ k, w k • p i x k)
    (full : ∀ i (j : Fin n), Submodule.span ℂ (Set.range fun x => p i x j) = ⊤)
    (hgeom : (∀ i, a i * d = g*n) → finrank ℚ R = 2*d →
      ∀ P : M →ₗ[R] M, ∃ r : D, ∀ z, P z = r • z) :
    logPreimage Γ L K = divisionSet Γ := by
  have proper : columnsAt base z ≠ ⊤ := by
    have h := (base.map (aeval z)).rank_le_card_width
    rw [Matrix.rank_eq_finrank_span_cols] at h
    change finrank K (columnsAt base z) ≤ Fintype.card J at h
    intro fullSpan
    rw [fullSpan,finrank_top,Module.finrank_pi,dim,generators] at h
    exact hsmall.not_ge h
  refine saturation_by_simple_tangents Γ L hr b action inc G lift onto base hz proper vertical
    restrict hd hm hsmall hsize a c hn hp π der hπ allowed ?_ p act full hgeom
  intro u x hx hu s hs
  obtain ⟨N,output,hout,param⟩ := test u x hx hu s hs
  exact sigma_generic_test (π s) der u N output hz hout param

end Q484.Curve

