import Q484.Mixed.ChartPackets
import Q484.Mixed.SeriesPolynomial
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
theorem chart_expansion (p : ℕ) [Fact p.Prime]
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
      let good := fun y : E.ambientPoints F =>
        N • y = 0 ∧ ((projectAmbient E F y).toMul.left ≫ φ) (⊥ : PrimeSpectrum F) ∈ U K a
      ∃ P : ρ → E.ambientPoints F → ℕ → MvPolynomial (Fin n) F,
      ∃ f : ρ → (F →ₐ[K] L) → E.ambientPoints L → L,
      (∀ i y, ¬ good y → P i y = 0) ∧
      (∀ y, good y → ∀ σ : F →ₐ[K] L, ∀ i,
        ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
        P i y = layerPolynomial (sectionJet C (fun a => D a) y hy (C.coord i)) ((j : F) / N) ∧
        let Y := e (((j : L) / N) • v) + receivingPoints E σ y
        ∃ hY : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
          f i σ Y = sectionValue C.U (C.coord i) Y.toMul.left hY) ∧
      ∀ (R : MvPolynomial ρ F) (σ : F →ₐ[K] L) (y : E.ambientPoints F) (B : ℝ),
        0 ≤ B → (∀ d ∈ R.support, ‖σ (R.coeff d)‖ ≤ B) →
        let Y := e (((j : L) / N) • v) + receivingPoints E σ y
        let Q := seriesPolynomial R (fun i => P i y)
        (∀ h, (Q h).totalDegree ≤ h) ∧
        HasSum (fun h => MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (Q h)))
          (MvPolynomial.eval (fun i => f i σ Y) (MvPolynomial.map σ.toRingHom R)) ∧
        ∀ h, ‖MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (Q h))‖ ≤
          B * (max 1 H)^R.totalDegree * (1/2 : ℝ)^h := by
  classical
  letI := (sectionConstants C).toAlgebra
  intro D hD
  obtain ⟨H,r,hH,hr,pack⟩ := chart_packets p L E c hc e he he0 ha hd han C hU gen hexp
    φ hφ a hV cor dense D hD
  refine ⟨H,r,hH,hr,?_⟩
  intro F _ _ _ τ N hn hp j v small good
  have data := pack τ N hn hp j v small
  dsimp only at data
  choose P f hdg hbad hgood hsum using data
  refine ⟨P,f,hbad,fun y hy σ i => hgood i y hy σ,?_⟩
  intro R σ y B hB hc' Y Q
  refine ⟨seriesPolynomial_degree R (fun i => P i y) (fun i => hdg i y),?_⟩
  exact seriesPolynomial_hasSum R (fun i => P i y) σ.toRingHom v (fun i => f i σ Y)
    (max 1 H) B (le_max_left _ _) hB hc' (fun i => (hsum i σ y).1)
    (fun i h => ((hsum i σ y).2 h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end
end Q484.Mixed
