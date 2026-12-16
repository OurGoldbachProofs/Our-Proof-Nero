import Q484.Mixed.DescendedReceiving
import Q484.Mixed.GermVelocity
import Q484.Readout.SectionEval
import Q484.AddGauss.Receiving
import Q484.AddGauss.Chart


open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Filter Topology

open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.AddGauss Q484.Spread Q484.Readout Q484.TangentBase
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped Classical in
theorem descended_ambient (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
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
    ∃ r : ℝ, 0 < r ∧ ∀ (y : E.ambientPoints L) (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U),
      (∀ i, ‖sectionValue C.U (C.coord i) y.toMul.left hy‖ ≤ H) →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (y + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
      ∀ i, orderedGauss (fun z => if h : (y + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U then
        sectionValue C.U (C.coord i) (y + e z).toMul.left h else 0) r H
        (fun m => sectionValue C.U (orderedDeriv
          (fun j k f => sectionConstants C (k.factorial : K)⁻¹ * (D j)^[k] f) m (C.coord i))
          y.toMul.left hy) := by
  classical
  letI := (sectionConstants C).toAlgebra
  intro D hD
  let B := baseChart L C
  let val := fun (y : fieldRows E.total L) (s : Γ(E.total.left,C.U)) =>
    if h : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U then sectionValue C.U s y.toMul.left h else 0
  let scale := fun (m : ℕ) (s : Γ(E.total.left,C.U)) => sectionConstants C (m.factorial : K)⁻¹ * s
  have direction := direction_section p L E c hc e he he0 ha hd han C D hD
  have hx (i : ρ) (y : E.ambientPoints L)
      (hy : pointSupport _ (ambientAddEquiv E.total L y).toMul ∈ B.U) :
      B.evalK (ambientAddEquiv E.total L y).toMul hy i = val y (C.coord i) := by
    have h := (baseOpen_mem L C.U y.toMul).mp hy
    unfold val
    rw [dif_pos h]
    exact baseCoords_eval L C.U C.coord y.toMul h hy i
  have hs (m : ℕ) (y : E.ambientPoints L)
      (hy : pointSupport _ (ambientAddEquiv E.total L y).toMul ∈ B.U) (s : Γ(E.total.left,C.U)) :
      val y (scale m s) = (m.factorial : L)⁻¹ * val y s := by
    have h := (baseOpen_mem L C.U y.toMul).mp hy
    unfold val
    simp only [dif_pos h]
    change sectionRing C y.toMul h (sectionConstants C (m.factorial : K)⁻¹ * s) =
      _ * sectionRing C y.toMul h s
    rw [map_mul,sectionRing_constants,map_inv₀,map_natCast]
  obtain ⟨r,hr,Hr⟩ := descended_receiving p L E c hc e he he0 ha hd han B
    (baseOpen_affine L C.U hU) (fun _ => H) (fun _ => hH)
    (baseCoords_surjective L C.U C.coord hU gen) val (fun j => D j) C.coord scale
    (fun i y hy => direction i y ((baseOpen_mem L C.U y.toMul).mp hy)) hx hs
  refine ⟨r,hr,?_⟩
  intro y hy hb
  have hm := (baseOpen_mem L C.U y.toMul).mpr hy
  obtain ⟨mem,series⟩ := Hr y hm (fun i =>
    (congrArg norm (baseCoords_eval L C.U C.coord y.toMul hy hm i)).le.trans (hb i))
  refine ⟨fun z hz => (baseOpen_mem L C.U (y + e z).toMul).mp (mem z hz), fun i => ?_⟩
  have h := series i
  simp only [val, dif_pos hy] at h
  refine ⟨h.1,fun z hz => ⟨(h.2 z hz).1,?_⟩⟩
  have hm' := (baseOpen_mem L C.U (y + e z).toMul).mp (mem z hz)
  simp only [dif_pos hm']
  exact (baseCoords_eval L C.U C.coord (y + e z).toMul hm' (mem z hz) i).symm.trans (h.2 z hz).2

end
end Q484.Mixed

