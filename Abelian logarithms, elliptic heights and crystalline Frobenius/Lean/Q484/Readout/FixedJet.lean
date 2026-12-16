import Q484.Readout.JetBridge
import Q484.Readout.FixedField

namespace Q484.Readout
open Q484.Main MvPolynomial Matrix

variable {ι K F : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
  [Field F] [Algebra F K]

theorem integral_aeval_embedding (ρ : K →+* ℂ) (z : ι → ℤ) (p : MvPolynomial ι ℚ) :
    ρ (aeval (fun i => (z i : K)) p) = aeval (fun i => (z i : ℂ)) p := by
  have h : ρ.comp (aeval (fun i => (z i : K)) : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom =
      (aeval (fun i => (z i : ℂ)) : MvPolynomial ι ℚ →ₐ[ℚ] ℂ).toRingHom := by
    ext <;> simp
  exact DFunLike.congr_fun h p

theorem fixed_jet_transport (σ : F →+* ℂ) (ρ : fixedExtensions σ K)
    (k : ℕ) (τ : ℂ) (Ω : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (U : Matrix ι ι ℂ)
    (hU : ∀ x, U *ᵥ x = τ • Ω.symm x) (a : ι → ℤ) (f : MvPolynomial ι ℚ) (z : ι → ℤ) :
    tensorAction k (τ • jetIncrementMatrix Ω (fun i => (z i : ℂ)))
      (fun w => ρ.val (aeval (fun i => (z i : K))
        (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w))) =
      sample k τ U (fun i => (z i : ℂ)) -
        (aeval (fun i => (z i : ℂ)) f / aeval (fun i => (a i : ℂ)) f) •
        sample k τ U (fun i => (a i : ℂ)) := by
  simp only [integral_aeval_embedding]
  exact jetTensor_transport k τ Ω U hU a f _

end Q484.Readout
