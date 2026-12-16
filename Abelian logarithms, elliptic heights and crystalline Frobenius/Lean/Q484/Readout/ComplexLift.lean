import Mathlib

namespace Q484.Readout

variable {K : Type*} [Field K] [CharZero K]

theorem complexLift (Ω : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] (σ : K →ₐ[ℚ] ℂ) :
    ∃ τ : Ω →ₐ[ℚ] ℂ, ∀ x : K, τ (algebraMap K Ω x) = σ x := by
  letI : Algebra K ℂ := σ.toRingHom.toAlgebra
  let τ : Ω →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨τ.restrictScalars ℚ, fun x => τ.commutes x⟩

theorem complexLift_algebraicClosure (σ : K →ₐ[ℚ] ℂ) :
    ∃ τ : AlgebraicClosure K →ₐ[ℚ] ℂ,
      ∀ x : K, τ (algebraMap K (AlgebraicClosure K) x) = σ x :=
  complexLift (AlgebraicClosure K) σ

end Q484.Readout
