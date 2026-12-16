import Q473Plus.Lie.BasisGrowth
namespace Q473Plus.Lie.Grid.Model

theorem free_growth {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : Decomposition (Module.finrank ℤ_[p] M))
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (φ : M →ₗ[ℤ_[p]] ℤ_[p])
    (sk : ∀ u v, A u v = -A v u)
    (jac : ∀ u v w, A u (A v w) = A (A u v) w + A v (A u w))
    (t m k : ℕ)
    (det : ∃ y ∈ layer A ⊤ (Module.finrank ℤ_[p] M), ¬ (p : ℤ_[p])^(t+1) ∣ φ y)
    (deep : ∀ y ∈ layer A ⊤ m, (p : ℤ_[p])^k ∣ φ y) :
    k ≤ universalBound (Module.finrank ℤ_[p] M) theory * 2^m * (t+1) :=
  basis_growth theory (Module.finBasis ℤ_[p] M).equivFun A φ sk jac t m k det deep

end Q473Plus.Lie.Grid.Model
