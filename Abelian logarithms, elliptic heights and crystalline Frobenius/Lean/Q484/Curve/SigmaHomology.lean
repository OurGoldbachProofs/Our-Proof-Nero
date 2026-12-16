import Q484.Curve.SigmaBlocks

namespace Q484.Curve
open Module

theorem saturation_by_sigma_graph
    {A K V : Type*} [AddCommGroup A] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (Γ : AddSubgroup A) (L : A →+ V)
    {R D M : Type*} [DivisionRing R] [DivisionRing D]
    [Algebra ℚ R] [FiniteDimensional ℚ R]
    [AddCommGroup M] [Module R M] [Module D M] [FiniteDimensional R M]
    [Module ℚ M] [IsScalarTower ℚ R M] [FiniteDimensional ℚ M]
    {m d g n : ℕ}
    (hr : finrank ℚ (Submodule.span ℚ (Rank.rationalTensor A '' (Γ : Set A))) = m*d)
    {B E : Type*} [AddCommGroup B] [Module ℚ B] [AddCommGroup E] [Module ℚ E] (b : B)
    (f : Fin m → R →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (gEval : Fin m → E →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (inc : R →ₗ[ℚ] E) (compat : ∀ i u, gEval i (inc u) = f i u)
    (G : A → Submodule ℚ (B × TensorProduct ℤ ℚ A))
    (lift : ∀ x ∈ logPreimage Γ L K, (b, Rank.rationalTensor A x) ∈ G x)
    (onto : ∀ x ∈ logPreimage Γ L K, ∀ y, ∃ w, (y,w) ∈ G x)
    (ker : ∀ x ∈ logPreimage Γ L K, ∀ w, (0,w) ∈ G x → w = 0)
    (extend : ∀ x ∈ logPreimage Γ L K, ∀ φ : B →ₗ[ℚ] TensorProduct ℤ ℚ A,
      (∀ y w, (y,w) ∈ G x ↔ φ y = w) → ∃ u : Fin m → E, ∑ i, gEval i (u i) = φ b)
    (rows : ∀ u : Fin m → E, ∀ x ∈ logPreimage Γ L K,
      ∑ i, gEval i (u i) = Rank.rationalTensor A x → ∀ i, u i ∈ LinearMap.range inc)
    (hd : 0 < d) (hm : d ∣ finrank ℚ R)
    (hsmall : m*d < g) (hsize : finrank ℚ M = 2*g)
    {I : Type*} [Nonempty I] (a : I → ℕ) (c : I → I)
    (hn : 0 < n) (hp : ∀ i, (a i + a (c i))*d = 2*g*n)
    (p : ∀ i, M →+ (Fin n → Fin (a i) → ℂ))
    (act : ∀ i (u : R) (x : M) (j : Fin n), ∃ w : Fin n → ℂ,
      p i (u • x) j = ∑ k, w k • p i x k)
    (full : ∀ i (j : Fin n), Submodule.span ℂ (Set.range fun x => p i x j) = ⊤)
    (hgeom : (∀ i, a i * d = g*n) → finrank ℚ R = 2*d →
      ∀ P : M →ₗ[R] M, ∃ r : D, ∀ z, P z = r • z) :
    logPreimage Γ L K = divisionSet Γ := by
  exact saturation_by_homology Γ L hr f
    (sigma_graph_cover Γ L b f gEval inc compat G lift onto ker extend rows)
    hd hm hsmall hsize a c hn hp p act full hgeom

theorem sigma_graph_finrank
    {A K V : Type*} [AddCommGroup A] [Field K]
    [AddCommGroup V] [Module K V]
    (Γ : AddSubgroup A) (L : A →+ V)
    {R : Type*} [AddCommGroup R] [Module ℚ R] [FiniteDimensional ℚ R] {m : ℕ}
    {B E : Type*} [AddCommGroup B] [Module ℚ B] [AddCommGroup E] [Module ℚ E] (b : B)
    (f : Fin m → R →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (gEval : Fin m → E →ₗ[ℚ] TensorProduct ℤ ℚ A)
    (inc : R →ₗ[ℚ] E) (compat : ∀ i u, gEval i (inc u) = f i u)
    (G : A → Submodule ℚ (B × TensorProduct ℤ ℚ A))
    (lift : ∀ x ∈ logPreimage Γ L K, (b, Rank.rationalTensor A x) ∈ G x)
    (onto : ∀ x ∈ logPreimage Γ L K, ∀ y, ∃ w, (y,w) ∈ G x)
    (ker : ∀ x ∈ logPreimage Γ L K, ∀ w, (0,w) ∈ G x → w = 0)
    (extend : ∀ x ∈ logPreimage Γ L K, ∀ φ : B →ₗ[ℚ] TensorProduct ℤ ℚ A,
      (∀ y w, (y,w) ∈ G x ↔ φ y = w) → ∃ u : Fin m → E, ∑ i, gEval i (u i) = φ b)
    (rows : ∀ u : Fin m → E, ∀ x ∈ logPreimage Γ L K,
      ∑ i, gEval i (u i) = Rank.rationalTensor A x → ∀ i, u i ∈ LinearMap.range inc)
    (dense : ∀ u : Fin m → R, ∑ i, f i (u i) = 0 → u = 0)
    (allowed : ∀ i u, f i u ∈ Submodule.span ℚ
      (Rank.rationalTensor A '' logPreimage Γ L K)) :
    finrank ℚ (Submodule.span ℚ (Rank.rationalTensor A '' logPreimage Γ L K)) =
      m * finrank ℚ R := by
  let e := sigmaDirectSum Γ L f dense allowed
    (sigma_graph_cover Γ L b f gEval inc compat G lift onto ker extend rows)
  rw [e.symm.finrank_eq, Module.finrank_pi_fintype]
  simp

end Q484.Curve

