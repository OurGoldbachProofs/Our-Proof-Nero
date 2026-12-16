import Q484.Readout.SectionPolynomialL
import Q484.PositiveSection.ZeroOtherWBounds

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Geometry Q484.Local Q484.Spread Q484.TangentBase MvPolynomial
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem zeroChartData {n l : ℕ} {ρ K : Type} [Field K] [NumberField K] [Fintype ρ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, aeval C.coord p = s)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l) :
    ∃ (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)) (b : ℕ) (G : ℝ),
      SectionDirectionsL (E := E) C c good Δ ∧ 0 ≤ G ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      ∃ W : Fin l → Unit ⊕ (Option (Fin n) × ρ) → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
        (∀ a u, (W a u).totalDegree ≤ b) ∧
        jointEnvelope (K := F) (fun z => ∃ a u m, (W a u).coeff m = z) G ∧
        (∀ (ψ : F →+* ℂ) a u m, ‖ψ ((W a u).coeff m)‖ ≤ Real.exp G) ∧
        ∀ {N : ℕ} [NeZero N] (label : (Fin n → ZMod N) →+ fieldRows E.total F)
          (x : FullGrid (Fin n) N), chartKeep C 0 label x →
          ∀ j, algebraicJet (fun t => zeroWordD W t) (aeval (zeroTupleCoord C label x)) (X j) =
            letterCoordinates C 0 label i e Δ x j := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,P,hP,hD,_⟩ := sectionPolynomialL (E := E) C hU c good gen
  obtain ⟨b,G,hG,H⟩ := zeroOtherWSection (E := E) C i e D P hP
  refine ⟨fun a => D a,b,G,hD,hG,?_⟩
  intro F _ _ _
  exact ⟨fun a u => MvPolynomial.map (algebraMap K F) (zeroOtherW i e P a u), H F⟩

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroChartData
