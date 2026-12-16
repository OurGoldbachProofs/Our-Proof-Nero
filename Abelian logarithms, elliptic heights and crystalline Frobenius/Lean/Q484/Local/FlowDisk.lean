import Q484.Local.FlowGerm
import Q484.Local.FlowTensorSeries
import Q484.Local.GraphChart
import Q484.Local.GraphExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj Topology ENNReal

namespace Q484.Local
attribute [local instance] chartAlgebra

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} [GrpObj A]
    [IsSeparated A.hom] {e : fieldSource K ⟶ A} (C : RegularChart A e ρ)
    (hC : IsAffineOpen C.U)
    {σ : Type*} [Fintype σ] {d : fieldSource K ⟶ A}
    (D : RegularChart A d σ) (hD : IsAffineOpen D.U)

include hC hD in
theorem translateDisc (y : schemePoints A (fieldSource K))
    (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (b : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ D.U})
    {r : ℝ≥0∞}
    (ha : ∀ f, ∃ P : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => chartEvaluation C (a z).1 (a z).2 f)
      P (0 : K) r)
    (hb : ∀ f, ∃ P : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => chartEvaluation D (b z).1 (b z).2 f)
      P (0 : K) r)
    (he : ∀ᶠ z in 𝓝 (0 : K), (b z).val = (a z).val ≫ pointTranslation y)
    (z : K) (hz : z ∈ Metric.eball (0 : K) r) :
    (b z).val = (a z).val ≫ pointTranslation y := by
  let ev := fun w : K => (graphTensorEval C D (a w).1 (b w).1 (a w).2 (b w).2).toRingHom
  have h := extendGraph (pointTranslation y).left A.hom
    (graphChart C D hC hD (pointTranslation y)) ev
    (flow_tensor_series (fun w => chartEvaluation C (a w).1 (a w).2)
      (fun w => chartEvaluation D (b w).1 (b w).2) ha hb)
  have localEq : ∀ᶠ w in 𝓝 (0 : K),
      (Spec.map (CommRingCat.ofHom (ev w)) ≫ graphChart C D hC hD (pointTranslation y)) ≫
        pullback.fst ((pointTranslation y).left ≫ A.hom) A.hom ≫ (pointTranslation y).left =
      (Spec.map (CommRingCat.ofHom (ev w)) ≫ graphChart C D hC hD (pointTranslation y)) ≫
        pullback.snd ((pointTranslation y).left ≫ A.hom) A.hom := by
    filter_upwards [he] with w hw
    obtain ⟨h₁, h₂⟩ := graphChart_points C D hC hD (pointTranslation y)
      (a w).1 (b w).1 (a w).2 (b w).2
    unfold ev
    rw [← Category.assoc, h₁, h₂]
    exact congrArg (fun x : fieldSource K ⟶ A => x.left) hw.symm
  have eq := h localEq z hz
  obtain ⟨h₁, h₂⟩ := graphChart_points C D hC hD (pointTranslation y)
    (a z).1 (b z).1 (a z).2 (b z).2
  unfold ev at eq
  rw [← Category.assoc, h₁, h₂] at eq
  exact Over.OverMorphism.ext eq.symm

/-- The overlap radius may depend on the translating point. The final
radius is exactly the common radius of the two given trajectories. -/
theorem translateFullFlow (p : ℕ) [Fact p.Prime] [CharZero K]
    [NormedAlgebra ℚ_[p] K] [LocallyOfFiniteType A.hom]
    (he : e = 1) (v : lieSpace A e) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (y : schemePoints A (fieldSource K))
    (hy : pointSupport A (e ≫ pointTranslation y) ∈ D.U)
    (H : Γ(A.left, D.U) →ₐ[K] DualNumber Γ(A.left, D.U))
    (hh : Spec.map (CommRingCat.ofHom H.toRingHom) ≫ hD.fromSpec =
      (dualTranslate (affineChartPoint D hD) (tangentOver v)).left)
    (F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U))
    (hf : Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hC.fromSpec =
      (dualTranslate (affineChartPoint C hC) (tangentOver v)).left)
    (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (b : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ D.U})
    {r : ℝ} (hr : 0 < r)
    (ha : ∀ f, ∃ P : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => chartEvaluation C (a z).1 (a z).2 f)
      P (0 : K) (ENNReal.ofReal r))
    (hb : ∀ f, ∃ P : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => chartEvaluation D (b z).1 (b z).2 f)
      P (0 : K) (ENNReal.ofReal r))
    (ea : ∀ z : K, ‖z‖ < r → ∀ f, chartEvaluation C (a z).1 (a z).2 f =
      ∑' n : ℕ, chartEvaluation C e C.he ((fun s => (F s).snd)^[n] f) *
        (n.factorial : K)⁻¹ * z ^ n)
    (eb : ∀ z : K, ‖z‖ < r → ∀ f, chartEvaluation D (b z).1 (b z).2 f =
      ∑' n : ℕ, chartEvaluation D (e ≫ pointTranslation y) hy ((fun s => (H s).snd)^[n] f) *
        (n.factorial : K)⁻¹ * z ^ n)
    (z : K) (hz : ‖z‖ < r) :
    (b z).val = (a z).val ≫ pointTranslation y := by
  obtain ⟨δ, hd, germ⟩ := flowTranslationGerm C hC D hD p he v ultra y hy H hh F hf
  refine translateDisc C hC D hD y a b ha hb ?_ z ?_
  · filter_upwards [Metric.ball_mem_nhds (0 : K) (lt_min hd hr)] with w hw
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hw
    exact germ w hw.1 _ _ (a w).2 (b w).2 (ea w hw.2) (eb w hw.2)
  · rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz

end Q484.Local


