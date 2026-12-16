import Q484.Tubes.ChartWeight
import Q484.Tubes.AnalyticCount

open AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 3000000 in
theorem chart_polar_count
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n g : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (w : fieldRows E.total ℂ → ℝ)
    (hne : ∃ x, w (label exp basis comparison x) ≠ 0)
    (hloc : ∀ x : Fin (g+1) → ℝ, ∃ (m k M : ℕ)
      (C : RegularChart E.total E.origin (Fin m)) (i : Fin m) (j : Fin k → Fin m),
      (label exp basis comparison x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U ∧
      ∀ (p : fieldRows E.total ℂ) (hp : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U),
      w p = ((Real.sqrt (1 + ∑ a, ‖C.eval p.toMul hp (j a)‖ ^ 2))⁻¹ : ℝ)^M *
        ‖C.eval p.toMul hp i‖)
    (b : Fin (g+1) → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
      eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (e : H ≃ (Fin (g+1) → Fin N)),
      (polarRows e (w ∘ label exp basis comparison) b a eps).card ≤
        ⌊C * (R ^ B)⁻¹ * (N : ℝ)^(g+1)⌋₊ := by
  apply analytic_polar_count exp basis comparison inc w hne _ b B hB
  intro x
  obtain ⟨m,k,M,C,i,j,hx,hw⟩ := hloc x
  exact chart_weight hexp t basis comparison C x hx i k M j w hw

end Q484.Tubes


