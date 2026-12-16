import Q484.Local.ReceivingFlow
import Q484.Local.Monomial
import Q484.Local.Tail
import Q484.Local.ChartProduct

open AlgebraicGeometry CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Local
attribute [local instance] chartAlgebra

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

/-- The error direction is the one used by Tensor.shiftHeight. -/
theorem receivingSeriesTail (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (a : ℕ → K) (z value : K) {δ M c P C : ℝ} (hz : ‖z‖ < δ)
    (series : value = ∑' n : ℕ, a n * z ^ n)
    (gauss : ∀ n, ‖a n‖ * δ ^ n ≤ M)
    (cost : M ≤ (2 : ℝ) ^ P) (ratio : ‖z‖ / δ ≤ (2 : ℝ) ^ (-c))
    (hp : 0 ≤ P) (hc : 0 < c) (scale : 41 ≤ c * C) :
    ‖value - ∑ n ∈ Finset.range (⌈C * P⌉₊ + 1), a n * z ^ n‖ ≤
      (2 : ℝ) ^ (-40 * P) := by
  have hd := (norm_nonneg z).trans_lt hz
  have hm := (mul_nonneg (norm_nonneg (a 0)) (pow_nonneg hd.le 0)).trans (gauss 0)
  rw [series, norm_sub_rev]
  exact (taylorGaussTail ultra a (fun n => z ^ n) (fun n => n) ⌈C * P⌉₊
    (Finset.range (⌈C * P⌉₊ + 1)) (fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    hm (norm_nonneg _) hz gauss (fun n => (norm_pow z n).le)
    (chartAbsolute a z hz gauss).of_norm.hasSum).trans
    (taylorPrecision (norm_nonneg _) hd cost ratio (taylorOrderBudget hp hc le_rfl scale))

/-- A common radius precedes the choice of the receiving point and section.
The section cost is uniform over all receiving points. -/
theorem receivingSectionTail (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {σ : Type*} [Fintype σ] {A : Over (Spec (.of K))} {d : fieldSource K ⟶ A}
    (D : RegularChart A d σ)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, D.U), ∃ P : MvPolynomial σ K, MvPolynomial.aeval D.coord P = f)
    (H : Γ(A.left, D.U) →ₐ[K] DualNumber Γ(A.left, D.U))
    (hH : ∀ f, (H f).fst = f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Γ(A.left, D.U), ∃ M : ℝ,
      ∀ (y : fieldSource K ⟶ A) (hy : pointSupport A y ∈ D.U),
      (∀ i, ‖D.evalK y hy i‖ ≤ w i) →
      ∀ (z : K) (u : fieldSource K ⟶ A) (hu : pointSupport A u ∈ D.U),
      ‖z‖ < δ →
      chartEvaluation D u hu f = (∑' n : ℕ, chartEvaluation D y hy
        ((fun b => (H b).snd)^[n] f) * (n.factorial : K)⁻¹ * z ^ n) →
      ∀ c P C : ℝ, M ≤ (2 : ℝ) ^ P → ‖z‖ / δ ≤ (2 : ℝ) ^ (-c) →
      0 ≤ P → 0 < c → 41 ≤ c * C →
      ‖chartEvaluation D u hu f - ∑ n ∈ Finset.range (⌈C * P⌉₊ + 1),
        chartEvaluation D y hy ((fun b => (H b).snd)^[n] f) *
          (n.factorial : K)⁻¹ * z ^ n‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  let der := dualDerivative H hH
  have hl (f g : Γ(A.left, D.U)) : der (f*g) = der f * g + f * der g := by
    rw [der.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]
  obtain ⟨δ, hd, h⟩ := regularChartRadius D p ultra w hw gen
    der.toLinearMap.toAddMonoidHom (fun k => der.map_algebraMap k) hl
  refine ⟨δ, hd, fun f => ?_⟩
  obtain ⟨M, hM⟩ := h f
  refine ⟨M, ?_⟩
  intro y hy bound z u hu hz series c P C cost ratio hp hc scale
  exact receivingSeriesTail ultra (fun n => chartEvaluation D y hy
    ((fun b => (H b).snd)^[n] f) * (n.factorial : K)⁻¹) z _ hz series
    (hM y hy bound z hz).2 cost ratio hp hc scale

set_option maxHeartbeats 1200000 in
theorem receivingFlowTail (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K]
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
      0 < δ ∧ ∀ f : Γ(A.left, D.U), ∃ M : ℝ,
      ∀ (y : schemePoints A (fieldSource K))
        (hy : pointSupport A (e ≫ pointTranslation y) ∈ D.U),
        (∀ i, ‖D.evalK (e ≫ pointTranslation y) hy i‖ ≤ w i) →
        ∀ z : K, ‖z‖ < δ →
        ∃ hz : pointSupport A ((a z).val ≫ pointTranslation y) ∈ D.U,
          (∀ i, ‖D.evalK ((a z).val ≫ pointTranslation y) hz i‖ ≤ w i) ∧
          ∀ c P L : ℝ, M ≤ (2 : ℝ) ^ P → ‖z‖ / δ ≤ (2 : ℝ) ^ (-c) →
          0 ≤ P → 0 < c → 41 ≤ c * L →
          ‖chartEvaluation D ((a z).val ≫ pointTranslation y) hz f -
            ∑ n ∈ Finset.range (⌈L * P⌉₊ + 1),
              chartEvaluation D (e ≫ pointTranslation y) hy ((fun b => (H b).snd)^[n] f) *
                (n.factorial : K)⁻¹ * z ^ n‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  obtain ⟨H, s, hh, hH, hs, flow⟩ := receivingFlow p C hC D hD he v ultra w hw gen F hf hr a sa
  obtain ⟨R, hR, bound⟩ := receivingSectionTail p D ultra w hw gen H hH
  have hd := lt_min (lt_min hr hs) hR
  refine ⟨H, min (min r s) R, hh, hd, fun f => ?_⟩
  obtain ⟨M, hM⟩ := bound f
  refine ⟨M, ?_⟩
  intro y hy hb z hz
  obtain ⟨hu, hbu, eq⟩ := flow y hy hb z (hz.trans_le (min_le_left _ _))
  refine ⟨hu, hbu, ?_⟩
  intro c P L cost ratio hp hc scale
  exact hM _ hy hb z _ hu (hz.trans_le (min_le_right _ _)) (eq f) c P L cost
    ((div_le_div_of_nonneg_left (norm_nonneg z) hd (min_le_right _ _)).trans ratio) hp hc scale

end Q484.Local
