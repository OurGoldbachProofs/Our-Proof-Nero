import Q484.Mixed.DescendedAmbient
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
theorem section_layers (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K]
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
    (H : ℝ) (hH : 0 < H) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    (∀ (M : Type) [NontriviallyNormedField M] [Algebra K M] (y : fieldRows E.total M)
      (hy : y.toMul.left (⊥ : PrimeSpectrum M) ∈ C.U) (s : Γ(E.total.left,C.U)) (i : Fin n),
      Lie.eval _ _ (baseTangentBasis M c hc i)
        ((translatedSectionChartL C y hy s).germ ()) =
      sectionValue C.U (D i s) y.toMul.left hy) →
    ∃ r : ℝ, 0 < r ∧ ∀ {F : Type} [Field F] [Algebra K F]
      (y : E.ambientPoints F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
      (i : ρ) (q : F),
      let coeff := fun m => sectionValue C.U (orderedDeriv
        (fun j k f => sectionConstants C (k.factorial : K)⁻¹ * (D j)^[k] f) m (C.coord i))
        y.toMul.left hy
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
  obtain ⟨r,hr,Hr⟩ := descended_ambient p L E c hc e he he0 ha hd han C hU gen H hH D hD
  refine ⟨r,hr,?_⟩
  intro F _ _ y hy i q coeff
  refine ⟨layerPolynomial_degree coeff q,?_⟩
  intro σ v hv hs Y
  have hσ : (receivingPoints E σ y).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U :=
    embedding_mem σ.toRingHom C.U y.toMul.left hy
  have hval (s : Γ(E.total.left,C.U)) :
      sectionValue C.U s (receivingPoints E σ y).toMul.left hσ =
        σ (sectionValue C.U s y.toMul.left hy) :=
    sectionValue_embedding σ.toRingHom C.U s y.toMul.left hy
  obtain ⟨mem,series⟩ := Hr _ hσ (fun j => (congrArg norm (hval (C.coord j))).le.trans (hv j))
  have hz : ‖σ q • v‖ ≤ r := hs.trans (half_le_self hr.le)
  have hY := mem _ hz
  have h := series i
  simp only [hval] at h
  have eq := (h.2 _ hz).2
  simp only [dif_pos hY] at eq
  refine ⟨hY,?_⟩
  simp only [layerPolynomial_eval]
  exact abelianLayer_gauss (fun m => σ (coeff m)) hr hH.le h.1 _ hs eq

end
end Q484.Mixed

