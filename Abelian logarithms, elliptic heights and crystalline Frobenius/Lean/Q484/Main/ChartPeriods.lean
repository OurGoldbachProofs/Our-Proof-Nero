import Q484.Arch.ComplexExponential
import Q484.Main.ArithmeticSelection
import Q484.Spread.LocalChart
import Q484.TangentBase.Basis

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Q484.Main
open Q484.Geometry Q484.Spread Q484.Readout Q484.TangentBase Module

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [IsAlgClosure K Ω] {A : AbelianVariety K}

set_option maxHeartbeats 1500000

/-- Bost §§4.2, 4.3 and (5.17) for an extension universal over the
algebraic closure. The tangent space is that of the complex base change
at the image of the identity, with no choice of tangent coordinates. -/
def bostPeriods (E : VectorExtension A) : Prop :=
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ exp : V →+ fieldRows E.total ℂ, Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      Module.Free ℤ exp.ker ∧ Module.Finite ℤ exp.ker ∧
      ∃ comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V,
        ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)

theorem match_period_rank {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (exp : V →+ G) [Module.Free ℤ exp.ker] [Module.Finite ℤ exp.ker]
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    {n : ℕ} (t : V ≃ₗ[ℂ] (Fin n → ℂ)) :
    Nonempty (Module.Basis (Fin n) ℤ exp.ker) := by
  let b := Module.finBasis ℤ exp.ker
  let B := (b.baseChange ℂ).map (comparison.trans t)
  have eq : n = finrank ℤ exp.ker := by
    simpa using Module.finrank_eq_card_basis B
  exact ⟨b.reindex (finCongr eq.symm)⟩

theorem chart_periods (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (h : bostPeriods E) :
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ (exp : V →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ exp.ker)
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)),
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      ∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0 := by
  intro V
  obtain ⟨exp,onto,hexp,free,fin,comparison,inc⟩ := h
  let t := baseCoordinates ℂ c hc
  obtain ⟨basis⟩ := match_period_rank exp comparison t
  refine ⟨exp,basis,comparison,t,onto,hexp,inc,fun _ => rfl,?_⟩
  intro i j
  simpa only [baseTangentBasis, Module.Basis.map_apply, Pi.basisFun_apply] using
    baseTangentBasis_eval ℂ c hc i j

end Q484.Main
