import Q484.Readout.GridJetValues
import Q484.Readout.SectionDirection

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}

set_option maxHeartbeats 3000000

/-- The differential operators are chosen over the base field before any
complex place or division point. Only the convergence radius depends on
the chosen embedding, row and section. -/
theorem allPlaceJets {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
    ∀ (x : fieldRows E.total L) (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (s : Γ(E.total.left, C.U)) (ψ : L →+* ℂ),
    letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] ℂ := { ψ with commutes' := fun _ => rfl }
    ∀ exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ,
      complexExponential E exp →
      ∃ r : ℝ, 0 < r ∧ ∀ z : Fin n → ℂ, ‖z‖ < r →
      HasSum (fun k => ψ (sectionJet C D x hx s k) * ∏ i, z i ^ k i)
        (sectionAt C s (restrictPoints E.total (embeddingArrow σ) x +
          exp ((baseCoordinates ℂ c good).symm z))) := by
  obtain ⟨D,hD⟩ := sectionDirections (E := E) C hU c good
  refine ⟨D,?_⟩
  intro x hx s ψ
  letI : Algebra K ℂ := (ψ.comp (algebraMap K L)).toAlgebra
  intro σ exp h
  exact sectionJet_hasSum C h (baseCoordinates ℂ c good) D hD σ x hx s

end Q484.Readout
