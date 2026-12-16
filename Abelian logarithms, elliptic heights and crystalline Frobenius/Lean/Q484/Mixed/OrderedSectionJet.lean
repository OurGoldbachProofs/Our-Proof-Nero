import Q484.Readout.FlowCommute
import Q484.Readout.SectionEval
import Q484.Readout.SectionPolynomialL
import Q484.Mixed.WordPerm
import Q484.Mixed.OrderedWord

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Spread

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem ordered_sectionJet {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp) {n : ℕ} (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (σ : F →ₐ[K] ℂ) (y : E.ambientPoints F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
    (s : Γ(E.total.left,C.U)) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
      SectionDirectionsL (E := E) C c hc (fun i => D i) →
      (fun m => sectionValue C.U (orderedDeriv
        (fun j k f => sectionConstants C (k.factorial : K)⁻¹ * (D j)^[k] f) m s)
        y.toMul.left hy) = sectionJet C (fun i => D i) y hy s := by
  letI := (sectionConstants C).toAlgebra
  intro D hD
  let ev : Γ(E.total.left,C.U) →ₐ[K] F :=
    { sectionRing C y.toMul hy with commutes' := sectionRing_constants C y.toMul hy }
  have dir (x : fieldRows E.total ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
      (a : Γ(E.total.left,C.U)) (i : Fin n) :
      Lie.eval _ _ ((baseCoordinates ℂ c hc).symm (Pi.single i 1))
        ((translatedSectionChart C x hx a).germ ()) =
      sectionValue C.U (D i a) x.toMul.left hx := by
    have hw : baseTangentBasis ℂ c hc i = (baseCoordinates ℂ c hc).symm (Pi.single i 1) := by
      change (baseCoordinates ℂ c hc).symm (Pi.basisFun ℂ (Fin n) i) = _
      rw [Pi.basisFun_apply]
    rw [← hw]
    exact hD.2 ℂ x hx a i
  funext m
  refine derivation_algebraicJet D ev s ?_ m
  intro k w w' hw
  exact flowCommute C h (baseCoordinates ℂ c hc) (fun i => D i) dir σ y hy s w w'
    (wordIndex_perm w w' hw)

end Q484.Mixed

