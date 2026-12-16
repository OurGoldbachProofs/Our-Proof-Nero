import Q484.AddChange.SectionEnvelope
import Q484.AddChange.LayerEnvelope

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.AddChange
open Q484.Geometry Q484.Readout Q484.Local Q484.Mixed Q484.Spread Q484.TangentBase
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

theorem sectionLayer {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (F : Fin n → ρ → MvPolynomial ρ K)
      (_ : ∀ i j, MvPolynomial.aeval C.coord (F i j) = D i (C.coord j)),
    ∃ (a b m : ℕ) (M : ℝ), 0 < b ∧ 1 ≤ M ∧
    ∀ {L X : Type} [Field L] [NumberField L] [Algebra K L]
      (y : X → fieldRows E.total L)
      (hy : ∀ x, (y x).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      {H : ℝ}, jointEnvelope (K := L)
        (fun z => ∃ x u, sectionValue C.U (C.coord u) (y x).toMul.left (hy x) = z) H →
      ∀ J N : ℕ, 0 < N → jointEnvelope (K := L)
        (fun z => ∃ xu : X × ρ, ∃ j h : ℕ, j ≤ N ∧ h ≤ J ∧ ∃ e,
          (layerPolynomial (sectionJet C (fun i => D i) (y xu.1) (hy xu.1) (C.coord xu.2))
            ((j : L) / N) h).coeff e = z)
        (sectionCost a b m J M H + J * Real.log N) := by
  letI := (sectionConstants C).toAlgebra
  dsimp only
  intro D F hF
  obtain ⟨a,b,m,M,hb,hM,h⟩ := sectionEnvelope (E := E) C D F hF
  refine ⟨a,b,m,M,hb,hM,?_⟩
  intro L X _ _ _ y hy H hxy J N hN
  exact layerEnvelope (fun xu : X × ρ =>
    sectionJet C (fun i => D i) (y xu.1) (hy xu.1) (C.coord xu.2)) J N hN (h y hy hxy J)

end Q484.AddChange
