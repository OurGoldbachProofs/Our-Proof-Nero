import Q484.Local.GroupFlow

open AlgebraicGeometry CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

private theorem shrinkFlowBall {f : K → K} {P : FormalMultilinearSeries K K K}
    {r s : ℝ} (h : HasFPowerSeriesOnBall f P 0 (ENNReal.ofReal r))
    (hs : 0 < s) (hle : s ≤ r) :
    HasFPowerSeriesOnBall f P 0 (ENNReal.ofReal s) := by
  have le := ENNReal.ofReal_le_ofReal hle
  refine ⟨le.trans h.r_le, ENNReal.ofReal_pos.mpr hs, ?_⟩
  intro z hz
  exact h.hasSum (Metric.eball_subset_eball le hz)

private theorem flowSumAt {f : K → K} {a : ℕ → K} {r : ℝ}
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars K a)
      0 (ENNReal.ofReal r)) (z : K) (hz : ‖z‖ < r) :
    f z = ∑' n : ℕ, a n * z ^ n := by
  have hm : z ∈ Metric.eball (0 : K) (ENNReal.ofReal r) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg z).trans_lt hz)).mpr hz
  simpa [FormalMultilinearSeries.ofScalars] using (h.hasSum hm).tsum_eq.symm

set_option maxHeartbeats 1000000 in
/-- A fixed origin trajectory can be used for every bounded receiving
point. The receiving radius is chosen before the point. -/
theorem receivingFlow (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K]
    {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (D : RegularChart A d σ) (hD : IsAffineOpen D.U)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, D.U), ∃ P : MvPolynomial σ K, MvPolynomial.aeval D.coord P = f)
    (F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U))
    (hf : Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hC.fromSpec =
      (dualTranslate (affineChartPoint C hC) (tangentOver v)).left)
    {r : ℝ} (hr : 0 < r)
    (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (sa : ∀ f, HasFPowerSeriesOnBall (fun z => chartEvaluation C (a z).1 (a z).2 f)
      (FormalMultilinearSeries.ofScalars K (fun n : ℕ =>
        chartEvaluation C e C.he ((fun s => (F s).snd)^[n] f) * (n.factorial : K)⁻¹))
      0 (ENNReal.ofReal r)) :
    ∃ (H : Γ(A.left, D.U) →ₐ[K] DualNumber Γ(A.left, D.U)) (s : ℝ),
      (Spec.map (CommRingCat.ofHom H.toRingHom) ≫ hD.fromSpec =
        (dualTranslate (affineChartPoint D hD) (tangentOver v)).left) ∧
      (∀ f, (H f).fst = f) ∧ 0 < s ∧ ∀ (y : schemePoints A (fieldSource K))
        (hy : pointSupport A (e ≫ pointTranslation y) ∈ D.U),
        (∀ i, ‖D.evalK (e ≫ pointTranslation y) hy i‖ ≤ w i) →
        ∀ z : K, ‖z‖ < min r s →
        ∃ hz : pointSupport A ((a z).val ≫ pointTranslation y) ∈ D.U,
          (∀ i, ‖D.evalK ((a z).val ≫ pointTranslation y) hz i‖ ≤ w i) ∧
          ∀ f, chartEvaluation D ((a z).val ≫ pointTranslation y) hz f =
            ∑' n : ℕ, chartEvaluation D (e ≫ pointTranslation y) hy
              ((fun u => (H u).snd)^[n] f) * (n.factorial : K)⁻¹ * z ^ n := by
  obtain ⟨H, hh, hz⟩ := dualGroupSections D hD (tangentOver v) (tangentOver_zero v he)
  let der := dualDerivative H hz
  have hl (f g : Γ(A.left, D.U)) : der (f*g) = der f * g + f * der g := by
    rw [der.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]
  obtain ⟨s, hs, flow⟩ := regularFlowFamily p D hD ultra w hw gen
    der.toLinearMap.toAddMonoidHom (fun k => der.map_algebraMap k) hl
  refine ⟨H, s, hh, hz, hs, ?_⟩
  intro y hy bound z h
  obtain ⟨b, _, hb, sb⟩ := flow _ hy bound
  have hp := lt_min hr hs
  have eq := translateFullFlow C hC D hD p he v ultra y hy H hh F hf a b hp
    (fun f => ⟨_, shrinkFlowBall (sa f) hp (min_le_left _ _)⟩)
    (fun f => ⟨_, shrinkFlowBall (sb f) hp (min_le_right _ _)⟩)
    (fun t ht f => flowSumAt (sa f) t (ht.trans_le (min_le_left _ _)))
    (fun t ht => (hb t (ht.trans_le (min_le_right _ _))).2.1) z h
  rw [← eq]
  have val := hb z (h.trans_le (min_le_right _ _))
  exact ⟨(b z).property, val.1, val.2.1⟩

end Q484.Local
