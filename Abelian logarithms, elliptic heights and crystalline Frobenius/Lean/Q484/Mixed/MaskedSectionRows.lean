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
open Q484.Division Q484.AddGauss Q484.Spread Q484.Readout Q484.TangentBase
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped Classical in
theorem masked_section_rows (p : ℕ) [Fact p.Prime]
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
      (good : E.ambientPoints F → Prop)
      (_ : ∀ y, good y → ∀ σ : F →ₐ[K] L,
        Q484.Main.rowBound E C.U C.coord H (receivingPoints E σ y))
      (N : ℕ), ¬ p ∣ N → ∀ (j : ℕ) (v : Fin n → L),
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ Metric.ball 0 (r/2)) →
      ∀ (i : ρ),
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
  obtain ⟨r,hr,Hr⟩ := section_jet_rows p L E c hc e he he0 ha hd han C hU gen hexp H hH D hD
  refine ⟨r,hr,?_⟩
  intro F _ _ _ τ good bound N hp j v small i
  let z := e (((j : L) / N) • v)
  let P := fun y : E.ambientPoints F =>
    if hy : good y ∧ y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U then
      layerPolynomial (sectionJet C (fun a => D a) y hy.2 (C.coord i)) ((j : F) / N)
    else 0
  let f := fun (σ : F →ₐ[K] L) (Y : E.ambientPoints L) =>
    if h : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U ∧
        ∃ y : E.ambientPoints F, good y ∧ Y = z + receivingPoints E σ y then
      sectionValue C.U (C.coord i) Y.toMul.left h.1 else 0
  have zero (y : E.ambientPoints F) (hy : ¬ good y) : P y = 0 := by simp [P,hy]
  have val (σ : F →ₐ[K] L) (y : E.ambientPoints F) (hy : good y)
      (hY : (z + receivingPoints E σ y).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
      f σ (z + receivingPoints E σ y) =
      sectionValue C.U (C.coord i) (z + receivingPoints E σ y).toMul.left hY := by
    unfold f
    exact dif_pos ⟨hY,y,hy,rfl⟩
  refine ⟨P,f,?_,zero,?_,?_⟩
  · intro y h
    unfold P
    split
    · exact layerPolynomial_degree _ _ _
    · simp
  · intro y hy σ
    obtain ⟨hm,Hm⟩ := Hr τ y σ (bound y hy σ)
    obtain ⟨_,hY,_⟩ := Hm i N hp j v small
    exact ⟨hm,dif_pos ⟨hy,hm⟩,hY,val σ y hy hY⟩
  intro σ y
  by_cases hy : good y
  · obtain ⟨hm,Hm⟩ := Hr τ y σ (bound y hy σ)
    obtain ⟨_,hY,hs,hb⟩ := Hm i N hp j v small
    have hp' : P y = layerPolynomial (sectionJet C (fun a => D a) y hm (C.coord i)) ((j : F) / N) :=
      dif_pos ⟨hy,hm⟩
    change HasSum _ (f σ (z + receivingPoints E σ y)) ∧ _
    rw [hp',val σ y hy hY]
    exact ⟨hs,hb⟩
  · have bad : ¬ ∃ x : E.ambientPoints F, good x ∧
        z + receivingPoints E σ y = z + receivingPoints E σ x := by
      rintro ⟨x,hx,heq⟩
      exact hy ((receivingPoints_injective E σ (add_left_cancel heq)).symm ▸ hx)
    have hf : f σ (z + receivingPoints E σ y) = 0 := by
      unfold f
      exact dif_neg (fun h => bad h.2)
    change HasSum _ (f σ (z + receivingPoints E σ y)) ∧ _
    rw [zero y hy,hf]
    simp only [Pi.zero_apply,map_zero,norm_zero]
    exact ⟨hasSum_zero,fun h => by positivity⟩

end
end Q484.Mixed
