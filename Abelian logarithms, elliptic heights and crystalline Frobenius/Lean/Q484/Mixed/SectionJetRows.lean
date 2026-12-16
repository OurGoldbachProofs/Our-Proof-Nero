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
open Q484.Division Q484.AddGauss Q484.Spread Q484.Readout Q484.TangentBase
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped Classical in
theorem section_jet_rows (p : ℕ) [Fact p.Prime]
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
      (y : E.ambientPoints F) (σ : F →ₐ[K] L)
      (_ : Q484.Main.rowBound E C.U C.coord H (receivingPoints E σ y)),
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ (i : ρ) (N : ℕ), ¬ p ∣ N → ∀ (j : ℕ) (v : Fin n → L),
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ Metric.ball 0 (r/2)) →
      let coeff := sectionJet C (fun a => D a) y hy (C.coord i)
      let P := layerPolynomial coeff ((j : F) / N)
      let Y := e (((j : L) / N) • v) + receivingPoints E σ y
      (∀ h, (P h).totalDegree ≤ h) ∧
      ∃ hY : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
        HasSum (fun h => MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (P h)))
          (sectionValue C.U (C.coord i) Y.toMul.left hY) ∧
        ∀ h, ‖MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (P h))‖ ≤
          H * (1/2 : ℝ)^h := by
  classical
  letI := (sectionConstants C).toAlgebra
  intro D hD
  obtain ⟨r,hr,Hr⟩ := section_jet_layers p L E c hc e he he0 ha hd han C hU gen hexp H hH D hD
  refine ⟨r,hr,?_⟩
  intro F _ _ _ τ y σ bound
  obtain ⟨hmem,hval⟩ := bound
  have hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U := by
    change y.toMul.left ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L)) ∈ C.U at hmem
    exact (Subsingleton.elim (α := PrimeSpectrum F)
      ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L)) ⊥) ▸ hmem
  refine ⟨hy,?_⟩
  intro i N hp j v small
  obtain ⟨hdeg,series⟩ := Hr τ y hy i ((j : F) / N)
  have hval' (a : ρ) : ‖σ (sectionValue C.U (C.coord a) y.toMul.left hy)‖ ≤ H :=
    (congrArg norm (sectionValue_embedding σ.toRingHom C.U (C.coord a) y.toMul.left hy)).symm.le.trans (hval a)
  have hN : ‖(N : L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
  have hs : ‖σ ((j : F) / N) • v‖ ≤ r / 2 := by
    have hh : ‖σ ((j : F) / N)‖ ≤ 1 := by
      rw [map_div₀,map_natCast,map_natCast,norm_div,hN,div_one]
      exact (local_norm p L).2.2.2 j
    exact le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using small _ hh)
  refine ⟨hdeg,?_⟩
  have h := series σ v hval' hs
  simp only [map_div₀, map_natCast, add_comm (receivingPoints E σ y)] at h
  exact h

end
end Q484.Mixed

