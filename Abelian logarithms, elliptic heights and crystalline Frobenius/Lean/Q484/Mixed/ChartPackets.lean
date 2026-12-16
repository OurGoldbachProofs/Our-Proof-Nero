import Q484.Mixed.MaskedSectionRows
import Q484.Mixed.UniformChart
import Q484.AddBounds.Fixed
import Q484.Mixed.SectionJetRows
import Q484.Main.SelectedRows
import Q484.Mixed.OrderedSectionJet
import Q484.Mixed.SectionJetLayers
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
open Q484.Main Q484.Projection.ProjectiveChart Q484.Division Q484.AddGauss Q484.Spread Q484.Readout Q484.TangentBase
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped Classical in
theorem chart_packets (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [IsAlgClosed L]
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
    {I : Type} [Fintype I] (φ : A.variety.left ⟶ space I K) [IsClosedImmersion φ]
    (hφ : φ ≫ projection I K = A.variety.hom) (a : I)
    (hV : E.projection.left ⁻¹ᵁ (φ ⁻¹ᵁ U K a) ≤ C.U)
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    SectionDirectionsL (E := E) C c hc (fun i => D i) →
    ∃ H r : ℝ, 0 < H ∧ 0 < r ∧ ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
      (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (j : ℕ) (v : Fin n → L),
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ Metric.ball 0 (r/2)) →
      ∀ (i : ρ),
      let good := fun y : E.ambientPoints F =>
        N • y = 0 ∧ ((projectAmbient E F y).toMul.left ≫ φ) (⊥ : PrimeSpectrum F) ∈ U K a
      ∃ P : E.ambientPoints F → ℕ → MvPolynomial (Fin n) F,
      ∃ f : (F →ₐ[K] L) → E.ambientPoints L → L,
      (∀ y h, (P y h).totalDegree ≤ h) ∧
      (∀ y, ¬ good y → P y = 0) ∧
      (∀ y, good y → ∀ σ : F →ₐ[K] L,
        ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
        P y = layerPolynomial (sectionJet C (fun a => D a) y hy (C.coord i)) ((j : F) / N) ∧
        let Y := e (((j : L) / N) • v) + receivingPoints E σ y
        ∃ hY : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
          f σ Y = sectionValue C.U (C.coord i) Y.toMul.left hY) ∧
      ∀ (σ : F →ₐ[K] L) (y : E.ambientPoints F),
        let Y := e (((j : L) / N) • v) + receivingPoints E σ y
        HasSum (fun h => MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (P y h))) (f σ Y) ∧
        ∀ h, ‖MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (P y h))‖ ≤ H * (1/2 : ℝ)^h := by
  classical
  letI := (sectionConstants C).toAlgebra
  intro D hD
  obtain ⟨H,hH,bound⟩ := Q484.AddBounds.fixed_receiving E φ hφ a C.U hV C.coord p L cor dense
  obtain ⟨r,hr,Hr⟩ := masked_section_rows p L E c hc e he he0 ha hd han C hU gen hexp H hH D hD
  refine ⟨H,r,hH,hr,?_⟩
  intro F _ _ _ τ N hn hp j v small i good
  refine Hr τ good ?_ N hp j v small i
  intro y hy σ
  have ht : N • receivingPoints E σ y = 0 := by rw [← map_nsmul,hy.1,map_zero]
  exact bound _ N hn hp ht ((receiving_chart_iff E φ a σ y).mpr hy.2)

end
end Q484.Mixed
