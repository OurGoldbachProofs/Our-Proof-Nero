import Q484.FourierCut.TubeRows
import Q484.Tubes.ProjectiveCount
import Q484.Tubes.ProjectiveReal
import Q484.Tubes.AmbientCount

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.FourierCut
open Q484.Tubes Q484.Projection.ProjectiveChart Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 3000000 in
theorem projective_siteTube_count
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n g : ℕ} {Idx : Type} [Fintype Idx]
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥)
    : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (margin : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * margin ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * margin →
      (siteTube N margin {x | projectiveNorm (projectPoint E e (label exp basis comparison x)) i < margin}).card *
        W ^ 40 ≤ Fintype.card (Fin (g+1) → Fin N) := by
  exact rows_siteTube_count (fun x => projectiveNorm (projectPoint E e (label exp basis comparison x)) i)
    (projective_polar_count hexp hs t basis comparison inc e i hi 0 41 (by norm_num))

end Q484.FourierCut

