import Q484.Readout.SchemeGrid
import Q484.TangentBase.Basis
import Q484.Geometry.UniversalStatement

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Q484.Arch
open Q484.Geometry Q484.Readout Q484.TangentBase

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
set_option maxHeartbeats 1600000

/-- Coordinate expression of the normalized analytic Lie exponential.
Bost §§4.2–4.3, with the defining normalization d(exp) at zero equal to
the identity. The local functions are sections on the complex base change.
The same additive map is used for the period lattice in (5.17). -/
def complexExponential (E : VectorExtension A)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ) : Prop :=
  ∀ {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
    (Fin n → ℂ)) (U : (ambientBase E.total ℂ).left.Opens)
    (hu : pointSupport _ (baseOrigin ℂ E.origin) ∈ U)
    (s : Γ((ambientBase E.total ℂ).left, U)),
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧
      (∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
        ∃ hz : pointSupport _ (ambientBasePoint (exp (t.symm z)).toMul) ∈ U,
          f z = sectionValue U s (ambientBasePoint (exp (t.symm z)).toMul).left hz) ∧
      ∀ v, fderiv ℂ f 0 v = Lie.eval _ _ (t.symm v)
        ((ambientBase E.total ℂ).left.presheaf.germ U _ hu s)

theorem complexExponential.chart {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ)) {ρ : Type} [Fintype ρ] (C : RegularChart E.total E.origin ρ)
    (i : ρ) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧
      (∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
        ∃ hz : (exp (t.symm z)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          f z = C.eval (exp (t.symm z)).toMul hz i) ∧
      ∀ v, fderiv ℂ f 0 v = Lie.eval _ _ (t.symm v) ((baseChart ℂ C).germ i) := by
  obtain ⟨f, hf, he, hd⟩ := h t (baseChart ℂ C).U (baseChart ℂ C).he
    ((baseChart ℂ C).coord i)
  refine ⟨f, hf, ?_, hd⟩
  filter_upwards [he] with z hz
  obtain ⟨hm, hv⟩ := hz
  refine ⟨(baseChart_mem ℂ C _).mp hm, hv.trans ?_⟩
  exact baseChart_eval ℂ C _ ((baseChart_mem ℂ C _).mp hm) hm i

end Q484.Arch
