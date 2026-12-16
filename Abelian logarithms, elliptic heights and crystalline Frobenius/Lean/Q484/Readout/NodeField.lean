import Q484.Readout.NodeFieldBounds
import Q484.Readout.NodeDerivativeFamily
import Q484.Readout.NodeDerivativeBound
import Q484.PositiveSection.ZeroDeriv
import Q484.Readout.NodeGeometryJet

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial

set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Algebra K ℂ] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {σ : Type} [Fintype σ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
local notation "Σ₀" => Unit ⊕ (Option (Fin n) × σ)

theorem nodeTaylor_of_field
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (Δ i s) y.toMul.left hy)
    (P : Fin n → σ → MvPolynomial σ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j))
    (ψ : F →ₐ[K] ℂ) (q : MvPolynomial Σ₀ F) :
    nodeTaylor (E := E) exp t C ψ.toRingHom q
      (nodeDerivativePolynomial (zeroWordD (nodeField (F := F) P)) q) := by
  intro s Y hy
  exact nodeDerivativeFamily_points C hexp t s Y hy Δ hΔ P hP ψ
    (zeroWordD (nodeField (F := F) P)) (fun i => nodeField_X P i _)
    (fun i l j => nodeField_X P i _) (fun i j => nodeField_X P i _) q

end Q484.Readout
