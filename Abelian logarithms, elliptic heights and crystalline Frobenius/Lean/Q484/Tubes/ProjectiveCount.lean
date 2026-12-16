import Q484.Tubes.ProjectiveReal
import Q484.Tubes.AmbientCount

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Tubes
open Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 3000000 in
theorem projective_polar_count
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {Idx : Type} [Fintype Idx]
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    (b : Fin (g+1) → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
      eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (grid : H ≃ (Fin (g+1) → Fin N)),
      (polarRows grid (fun x => projectiveNorm (projectPoint E e (label exp basis comparison x)) i) b a eps).card ≤
        ⌊C * (R ^ B)⁻¹ * (N : ℝ)^(g+1)⌋₊ := by
  exact ambient_polar_count hexp t basis comparison inc
    (fun p => projectiveNorm (projectPoint E e p) i)
    (projective_real hexp hs t basis comparison e i hi)
    (fun x => projective_local E e i (label exp basis comparison x)) b B hB

end Q484.Tubes


