import Q484.Curve.SigmaExpansion
import Q484.Curve.SigmaRows

namespace Q484.Curve
open Module

theorem saturation_by_sigma_coordinates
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
    (ker : ∀ x ∈ logPreimage Γ L K, ∀ w, (0,w) ∈ G x → w = 0)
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
      ∀ v : Fin m → T, LinearIndependent ℂ (fun i => sigmaStack (π s) v i) →
      ∀ r, π s (∑ j, der (u j) (v j)) r ∈
        Submodule.span ℂ (Set.range fun i => sigmaStack (π s) v i))
    (p : ∀ i, M →+ (Fin n → Fin (a i) → ℂ))
    (act : ∀ i (u : R) (x : M) (j : Fin n), ∃ w : Fin n → ℂ,
      p i (u • x) j = ∑ k, w k • p i x k)
    (full : ∀ i (j : Fin n), Submodule.span ℂ (Set.range fun x => p i x j) = ⊤)
    (hgeom : (∀ i, a i * d = g*n) → finrank ℚ R = 2*d →
      ∀ P : M →ₗ[R] M, ∃ r : D, ∀ z, P z = r • z) :
    logPreimage Γ L K = divisionSet Γ := by
  have rows := sigma_rows Γ L (fun i => sigmaPointEval action (b i)) inc a π der hπ allowed test
  exact saturation_by_homology Γ L hr (fun i => (sigmaPointEval action (b i)).comp inc)
    (sigma_graph_cover_of_coordinates Γ L b action inc G lift onto ker restrict rows)
    hd hm hsmall hsize a c hn hp p act full hgeom

end Q484.Curve
