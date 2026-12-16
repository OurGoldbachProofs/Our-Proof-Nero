import Q484.Rank.FiniteDefinition
import Q484.Rank.ProjectionOrbit

namespace Q484.Rank

theorem finite_conjugateAdd_of_definition {K : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction (K ≃ₐ[ℚ] K) X] [DistribMulAction (K ≃ₐ[ℚ] K) Y]
    {ι : Type*} [Finite ι] (q : X →+ Y) (a : ι → K)
    (hfix : ∀ σ : K ≃ₐ[ℚ] K, (∀ i, σ (a i) = a i) → ∀ x, q (σ • x) = σ • q x) :
    (Set.range (fun σ : K ≃ₐ[ℚ] K => conjugateAdd σ q)).Finite := by
  apply finite_orbit_of_definition a
  intro σ τ h
  have he : conjugateAdd (τ⁻¹ * σ) q = q := by
    apply AddMonoidHom.ext
    intro x
    change (τ⁻¹ * σ) • q ((τ⁻¹ * σ)⁻¹ • x) = q x
    rw [← hfix _ h, smul_inv_smul]
  have ht := congrArg (conjugateAdd τ) he
  rw [conjugateAdd_mul, mul_inv_cancel_left] at ht
  exact ht

end Q484.Rank
