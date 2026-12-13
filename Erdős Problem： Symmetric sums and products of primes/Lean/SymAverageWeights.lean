import Mathlib
open MeasureTheory Filter
open scoped Topology
namespace Sym.Average
variable {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (T : ℤ → Ω → Ω)
  (hT : ∀ n, Measurable (T n)) {m : ℕ} (lam : Fin m → AddCircle (1:ℝ))
  (χ : (Fin m → AddCircle (1:ℝ)) → ℝ)
  {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)

include hT hA hB hC in
theorem triple_indicator (n : ℤ) :
    P.real ((T (-n) ⁻¹' A) ∩ B ∩ (T n ⁻¹' C)) =
      ∫ ω, A.indicator (fun _ => (1:ℝ)) (T (-n) ω) * B.indicator (fun _ => (1:ℝ)) ω *
        C.indicator (fun _ => (1:ℝ)) (T n ω) ∂P := by
  have hm := ((hA.preimage (hT (-n))).inter hB).inter (hC.preimage (hT n))
  rw [← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases a : T (-n) ω ∈ A <;> by_cases b : ω ∈ B <;> by_cases c : T n ω ∈ C <;>
    simp [Set.indicator, a, b, c]

private theorem bounded_triple (u v w : Ω → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bv : ∀ x, ‖v x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1) :
    Integrable (fun x => u x * v x * w x) P := by
  apply Integrable.of_bound ((hu.mul hv).mul hw).aestronglyMeasurable 1
  filter_upwards with x
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (bu x) (norm_nonneg _) (bv x)) (norm_nonneg _) (bw x)

include hT hA hB hC in
theorem projected_zero (h : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    χ (n • lam) * P.real ((T (-(n:ℤ)) ⁻¹' A) ∩ B ∩ (T (n:ℤ) ⁻¹' C))) atTop (𝓝 0))
    (U W : Ω → ℝ) (hu : Measurable U) (hw : Measurable W)
    (bu : ∀ x, ‖U x‖ ≤ 1) (bw : ∀ x, ‖W x‖ ≤ 1)
    (left : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • lam) *
      ∫ ω, (A.indicator (fun _ => (1:ℝ)) (T (-(n:ℤ)) ω) - U (T (-(n:ℤ)) ω)) *
      B.indicator (fun _ => (1:ℝ)) ω * C.indicator (fun _ => (1:ℝ)) (T (n:ℤ) ω) ∂P) atTop (𝓝 0))
    (right : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • lam) *
      ∫ ω, U (T (-(n:ℤ)) ω) * B.indicator (fun _ => (1:ℝ)) ω *
      (C.indicator (fun _ => (1:ℝ)) (T (n:ℤ) ω) - W (T (n:ℤ) ω)) ∂P) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • lam) *
      ∫ ω, U (T (-(n:ℤ)) ω) * B.indicator (fun _ => (1:ℝ)) ω *
      W (T (n:ℤ) ω) ∂P) atTop (𝓝 0) := by
  have t := (h.sub left).sub right
  simp only [sub_zero] at t
  apply t.congr'
  filter_upwards with N
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [triple_indicator P T hT hA hB hC]
  have bound : ∀ (S : Set Ω) x, ‖S.indicator (fun _ => (1:ℝ)) x‖ ≤ 1 := by
    intro S x
    by_cases hx : x ∈ S <;> simp [hx]
  have iA : Measurable (A.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hA
  have iB : Measurable (B.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hB
  have iC : Measurable (C.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hC
  have i1 := bounded_triple P _ _ _ (iA.comp (hT (-(n:ℤ)))) iB (iC.comp (hT n))
    (fun x => bound A _) (bound B) (fun x => bound C _)
  have i2 := bounded_triple P _ _ _ (hu.comp (hT (-(n:ℤ)))) iB (iC.comp (hT n))
    (fun x => bu _) (bound B) (fun x => bound C _)
  have i3 := bounded_triple P _ _ _ (hu.comp (hT (-(n:ℤ)))) iB (hw.comp (hT n))
    (fun x => bu _) (bound B) (fun x => bw _)
  simp only [Function.comp_def] at i1 i2 i3
  simp only [sub_mul, mul_sub, integral_sub i1 i2, integral_sub i2 i3]
  ring
#print axioms projected_zero
end Sym.Average
