import Q484.Local.ReceivingTail

open AlgebraicGeometry CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Local
attribute [local instance] chartAlgebra
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

set_option maxHeartbeats 1200000 in
theorem receivingFlowPair (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K]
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
    ∃ (H : Γ(A.left, D.U) →ₐ[K] DualNumber Γ(A.left, D.U)) (δ : ℝ),
      (Spec.map (CommRingCat.ofHom H.toRingHom) ≫ hD.fromSpec =
        (dualTranslate (affineChartPoint D hD) (tangentOver v)).left) ∧
      0 < δ ∧ ∀ f : Γ(A.left, D.U), ∃ B : ℝ,
      ∀ (y : schemePoints A (fieldSource K))
        (hy : pointSupport A (e ≫ pointTranslation y) ∈ D.U),
        (∀ i, ‖D.evalK (e ≫ pointTranslation y) hy i‖ ≤ w i) →
        ∀ z : K, ‖z‖ < δ →
        ∃ hz : pointSupport A ((a z).val ≫ pointTranslation y) ∈ D.U,
          (∀ i, ‖D.evalK ((a z).val ≫ pointTranslation y) hz i‖ ≤ w i) ∧
          ∀ M c P L : ℝ, B ≤ (2 : ℝ) ^ M → M ≤ P → ‖z‖ / δ ≤ (2 : ℝ) ^ (-c) →
          0 ≤ P → 0 < c → 41 ≤ c * L →
          ‖chartEvaluation D ((a z).val ≫ pointTranslation y) hz f -
            ∑ n ∈ Finset.range (⌈L * P⌉₊ + 1),
              chartEvaluation D (e ≫ pointTranslation y) hy ((fun b => (H b).snd)^[n] f) *
                (n.factorial : K)⁻¹ * z ^ n‖ ≤ (2 : ℝ) ^ (-40 * P) ∧
          ‖chartEvaluation D ((a z).val ≫ pointTranslation y) hz f‖ ≤ (2 : ℝ) ^ M := by
  obtain ⟨H, δ, hh, hd, ht⟩ := receivingFlowTail p C hC D hD he v ultra w hw gen F hf hr a sa
  refine ⟨H, δ, hh, hd, fun f => ?_⟩
  obtain ⟨B, hB⟩ := ht f
  obtain ⟨q, hq⟩ := gen f
  obtain ⟨T, hT⟩ := generatedChartBound D.coord w q
  rw [hq] at hT
  refine ⟨max B T, ?_⟩
  intro y hy hb z hz
  obtain ⟨hu, bound, tail⟩ := hB y hy hb z hz
  refine ⟨hu, bound, ?_⟩
  intro M c P L cost small ratio hp hc scale
  have budget := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) small
  refine ⟨tail c P L (((le_max_left _ _).trans cost).trans budget) ratio hp hc scale, ?_⟩
  exact (chartBound_eval ultra (chartEvaluation D _ hu) bound hT).trans
    ((le_max_right _ _).trans cost)

end Q484.Local
