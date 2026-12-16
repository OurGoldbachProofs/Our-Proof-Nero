import Q484.PositiveSection.ZeroOtherWBounds
import Q484.Readout.SectionPolynomialL
import Q484.FourierCut.GridShiftPhase
import Q484.Readout.ShiftBasis

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.NodeVary
open Q484.Geometry Q484.Readout Q484.Spread Q484.TangentBase Q484.Local Q484.PositiveSection
open Q484.FourierCut Q484.Main Q484.Stopping MvPolynomial
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)

theorem jetWordOfSection :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P₁ : Fin n → ρ → MvPolynomial ρ K),
      (∀ i j, aeval C.coord (P₁ i j) = D i (C.coord j)) →
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    ∃ (b₀ : ℕ) (Hw : ℝ), 0 ≤ Hw ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
    ∃ W : Fin d → (Unit ⊕ (Option (Fin n) × ρ)) → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
      (∀ t j, (W t j).totalDegree ≤ b₀) ∧
      jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) Hw ∧
      (∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw) ∧
      ∀ {N : ℕ} [NeZero N] (label : (Fin n → ZMod N) →+ fieldRows E.total F)
        (x : FullGrid (Fin n) N), chartKeep C 0 label x → ∀ j,
        algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
          letterCoordinates C 0 label ((flattenShift n).symm (.inl ())) (Readout.shiftBlock (flattenShift n))
            (fun i => D i) x j := by
  letI := (sectionConstants C).toAlgebra
  intro D P₁ hP d
  obtain ⟨b₀,Hw,hG,hW⟩ := zeroOtherWSection (E := E) C ((flattenShift n).symm (.inl ()))
    (Readout.shiftBlock (flattenShift n)) D P₁ hP
  refine ⟨b₀,Hw,hG,?_⟩
  intro F _ _ _
  exact ⟨fun a u => MvPolynomial.map (algebraMap K F)
    (zeroOtherW ((flattenShift n).symm (.inl ())) (Readout.shiftBlock (flattenShift n)) P₁ a u),hW F⟩

theorem jetSectionWord [Algebra K ℂ] (hU : IsAffineOpen C.U)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, aeval C.coord p = s) :
    ∃ (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
      (P₁ : Fin n → ρ → MvPolynomial ρ K),
    (letI := (sectionConstants C).toAlgebra
     ∀ i j, aeval C.coord (P₁ i j) = Δ i (C.coord j)) ∧
    SectionDirectionsL (E := E) C params good Δ ∧
    (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ ((baseCoordinates ℂ params good).symm (Pi.single i 1))
        ((translatedSectionChart C y hy s).germ ()) = sectionValue C.U (Δ i s) y.toMul.left hy) ∧
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    ∃ (b₀ : ℕ) (Hw : ℝ), 0 ≤ Hw ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
    ∃ W : Fin d → (Unit ⊕ (Option (Fin n) × ρ)) → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
      (∀ t j, (W t j).totalDegree ≤ b₀) ∧
      jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) Hw ∧
      (∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw) ∧
      ∀ {N : ℕ} [NeZero N] (label : (Fin n → ZMod N) →+ fieldRows E.total F)
        (x : FullGrid (Fin n) N), chartKeep C 0 label x → ∀ j,
        algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
          letterCoordinates C 0 label ((flattenShift n).symm (.inl ())) (Readout.shiftBlock (flattenShift n))
            Δ x j := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,P₁,hP,hD,hΔ⟩ := sectionPolynomialL (E := E) C hU params good gen
  exact ⟨fun i => D i,P₁,hP,hD,hΔ,jetWordOfSection (E := E) C D P₁ hP⟩

end Q484.NodeVary
#print axioms Q484.NodeVary.jetWordOfSection
#print axioms Q484.NodeVary.jetSectionWord
