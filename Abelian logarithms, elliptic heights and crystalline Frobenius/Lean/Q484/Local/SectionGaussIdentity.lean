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
theorem section_jet_gauss (p : ℕ) [Fact p.Prime]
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
      (σ : F →ₐ[K] L),
      (∀ j, ‖σ (sectionValue C.U (C.coord j) y.toMul.left hy)‖ ≤ H) →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
          (receivingPoints E σ y + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
      ∀ i, let b := fun m => σ (sectionJet C (fun j => D j) y hy (C.coord i) m);
           (∀ m, ‖b m‖ * r ^ (∑ j, m j) ≤ H) ∧
           ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
             Summable (fun m => ‖b m * ∏ j, z j ^ m j‖) ∧
             sectionValue C.U (C.coord i) (receivingPoints E σ y + e z).toMul.left (hm z hz) =
               ∑' m, b m * ∏ j, z j ^ m j := by
  classical
  letI := (sectionConstants C).toAlgebra
  intro D hD
  obtain ⟨r,hr,Hr⟩ := descended_ambient p L E c hc e he he0 ha hd han C hU gen H hH D hD.2
  refine ⟨r,hr,?_⟩
  intro F _ _ _ τ y hy σ hv
  have hσ : (receivingPoints E σ y).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U :=
    embedding_mem σ.toRingHom C.U y.toMul.left hy
  have hval (s : Γ(E.total.left,C.U)) :
      sectionValue C.U s (receivingPoints E σ y).toMul.left hσ =
        σ (sectionValue C.U s y.toMul.left hy) :=
    sectionValue_embedding σ.toRingHom C.U s y.toMul.left hy
  obtain ⟨mem,series⟩ := Hr _ hσ (fun j => (congrArg norm (hval (C.coord j))).le.trans (hv j))
  refine ⟨mem,?_⟩
  intro i
  rw [← ordered_sectionJet C hexp c hc τ y hy (C.coord i) D hD]
  have h := series i
  simp only [hval] at h
  refine ⟨h.1,fun z hz => ⟨(h.2 z hz).1,?_⟩⟩
  have eq := (h.2 z hz).2
  simp only [dif_pos (mem z hz)] at eq
  exact eq

end
end Q484.Mixed
