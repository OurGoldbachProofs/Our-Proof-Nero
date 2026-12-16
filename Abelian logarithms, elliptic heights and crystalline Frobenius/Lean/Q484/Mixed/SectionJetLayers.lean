import Q484.Mixed.OrderedSectionJet
import Q484.Mixed.SectionLayers
import Q484.Mixed.LayerPolynomial
import Q484.Readout.ChartOrbit
import Q484.Division.ReceivingRows
import Q484.Mixed.DescendedReceiving
import Q484.Mixed.GermVelocity
import Q484.Readout.SectionEval
import Q484.AddGauss.Receiving
import Q484.AddGauss.Chart


open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Filter Topology

open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Division Q484.AddGauss Q484.Spread Q484.Readout Q484.TangentBase
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped Classical in
theorem section_jet_layers (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord))
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : Q484.Arch.complexExponential E exp)
    (H : ℝ) (hH : 0 < H) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    SectionDirectionsL (E := E) C c hc (fun i => D i) →
    ∃ r : ℝ, 0 < r ∧ ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
      (y : E.ambientPoints F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
      (i : ρ) (q : F),
      let coeff := sectionJet C (fun j => D j) y hy (C.coord i)
      (∀ h, (layerPolynomial coeff q h).totalDegree ≤ h) ∧
      ∀ (σ : F →ₐ[K] L) (v : Fin n → L),
      (∀ j, ‖σ (sectionValue C.U (C.coord j) y.toMul.left hy)‖ ≤ H) →
      ‖σ q • v‖ ≤ r / 2 →
      let Y := receivingPoints E σ y + e (σ q • v)
      ∃ hY : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
        HasSum (fun h => MvPolynomial.eval v (MvPolynomial.map σ.toRingHom
          (layerPolynomial coeff q h))) (sectionValue C.U (C.coord i) Y.toMul.left hY) ∧
        ∀ h, ‖MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (layerPolynomial coeff q h))‖ ≤
          H * (1/2 : ℝ)^h := by
  classical
  letI := (sectionConstants C).toAlgebra
  intro D hD
  obtain ⟨r,hr,Hr⟩ := section_layers p L E c hc e he he0 ha hd han C hU gen H hH D hD.2
  refine ⟨r,hr,?_⟩
  intro F _ _ _ τ y hy i q
  have hs := Hr y hy i q
  rw [← ordered_sectionJet C hexp c hc τ y hy (C.coord i) D hD]
  exact hs

end
end Q484.Mixed
