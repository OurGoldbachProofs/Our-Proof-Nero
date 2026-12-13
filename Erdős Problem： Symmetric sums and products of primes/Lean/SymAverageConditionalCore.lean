import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Filter Set
namespace Sym.Average
noncomputable section
variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] (P : Measure Ω)

def proj (z : Ω → K) (S : Set Ω) (x : K) : ℝ :=
  min (((P.restrict S).map z).rnDeriv (P.map z) x).toReal 1

theorem proj_measurable (z : Ω → K) (S : Set Ω) : Measurable (proj P z S) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const

theorem proj_nonneg (z : Ω → K) (S : Set Ω) (x : K) : 0 ≤ proj P z S x :=
  le_min ENNReal.toReal_nonneg zero_le_one

theorem proj_le_one (z : Ω → K) (S : Set Ω) (x : K) : proj P z S x ≤ 1 :=
  min_le_right _ _

variable [IsFiniteMeasure P] {z : Ω → K} {μ : Measure K} [IsFiniteMeasure μ] {S : Set Ω} {B : Set K}

theorem proj_dom (hz : MeasurePreserving z P μ) (S : Set Ω) :
    (P.restrict S).map z ≤ μ := by
  rw [← hz.map_eq]
  exact Measure.map_mono_of_aemeasurable Measure.restrict_le_self hz.measurable.aemeasurable

theorem proj_ae (hz : MeasurePreserving z P μ) (S : Set Ω) :
    proj P z S =ᵐ[μ] fun x => (((P.restrict S).map z).rnDeriv μ x).toReal := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (proj_dom P hz S)] with x hx
  unfold proj
  rw [hz.map_eq]
  exact min_eq_left (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx)

theorem setIntegral_proj (hz : MeasurePreserving z P μ) (hS : MeasurableSet S)
    (hB : MeasurableSet B) :
    ∫ x in B, proj P z S x ∂μ = P.real (S ∩ z ⁻¹' B) := by
  rw [integral_congr_ae (ae_restrict_of_ae (proj_ae P hz S)),
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le (proj_dom P hz S)),
    measureReal_def, Measure.map_apply hz.measurable hB, Measure.restrict_apply (hz.measurable hB),
    inter_comm, measureReal_def]

theorem proj_integrable (z : Ω → K) (S : Set Ω) : Integrable (proj P z S) μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono (proj_measurable P z S).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (proj_nonneg P z S x)] using (proj_le_one P z S x))

theorem proj_pos_iff (hz : MeasurePreserving z P μ) (hS : MeasurableSet S)
    (hB : MeasurableSet B) :
    0 < P (S ∩ z ⁻¹' B) ↔ 0 < μ ({x | 0 < proj P z S x} ∩ B) := by
  have supp : Function.support (proj P z S) = {x | 0 < proj P z S x} := by
    ext x
    exact (proj_nonneg P z S x).lt_iff_ne'.symm
  have pos : 0 < P.real (S ∩ z ⁻¹' B) ↔ 0 < P (S ∩ z ⁻¹' B) := by
    simp [measureReal_def, ENNReal.toReal_pos_iff, measure_ne_top, lt_top_iff_ne_top, pos_iff_ne_zero]
  rw [← pos, ← setIntegral_proj P hz hS hB,
    setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (proj_nonneg P z S))
      (proj_integrable P z S).integrableOn, supp]

theorem proj_ae_pos (hz : MeasurePreserving z P μ) (hS : MeasurableSet S) :
    ∀ᵐ ω ∂P, ω ∈ S → 0 < proj P z S (z ω) := by
  let B := {x | 0 < proj P z S x}
  have hb : MeasurableSet B := measurableSet_lt measurable_const (proj_measurable P z S)
  have h : P (S ∩ z ⁻¹' Bᶜ) = 0 := by
    by_contra hn
    have pos := (proj_pos_iff P hz hS hb.compl).mp (pos_of_ne_zero hn)
    change 0 < μ (B ∩ Bᶜ) at pos
    simp at pos
  rw [ae_iff]
  exact measure_mono_null (fun ω hn => by simpa [B] using hn) h
theorem proj_orthogonal (hz : MeasurePreserving z P μ) (hS : MeasurableSet S)
    (f : K → ℂ) (hf : Measurable f) (hi : Integrable f μ) :
    ∫ x, (S.indicator (fun _ => (1 : ℝ)) x - proj P z S (z x)) • f (z x) ∂P = 0 := by
  have hfi : Integrable (fun x => f (z x)) P := hz.integrable_comp_of_integrable hi
  have hpi : Integrable (fun x => proj P z S x • f x) μ := by
    refine hi.mono ((proj_measurable P z S).smul hf).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (proj_nonneg P z S x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (proj_le_one P z S x)
  have hS' : (fun x => S.indicator (fun _ => (1 : ℝ)) x • f (z x)) =
      S.indicator (fun x => f (z x)) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  simp only [sub_smul]
  have eq : ∫ x, proj P z S (z x) • f (z x) ∂P = ∫ x in S, f (z x) ∂P := by
    calc
      _ = ∫ x, proj P z S x • f x ∂μ := by
        rw [← hz.map_eq]
        exact (integral_map hz.measurable.aemeasurable ((proj_measurable P z S).smul hf).aestronglyMeasurable).symm
      _ = ∫ x, (((P.restrict S).map z).rnDeriv μ x).toReal • f x ∂μ :=
        integral_congr_ae ((proj_ae P hz S).mono (fun x hx => by simp only [hx]))
      _ = ∫ x, f x ∂(P.restrict S).map z :=
        integral_rnDeriv_smul (Measure.absolutelyContinuous_of_le (proj_dom P hz S))
      _ = _ := integral_map hz.measurable.aemeasurable hf.aestronglyMeasurable
  have a : Integrable (fun x => S.indicator (fun _ => (1 : ℝ)) x • f (z x)) P := hS'.symm ▸ hfi.indicator hS
  have b : Integrable (fun x => proj P z S (z x) • f (z x)) P := hz.integrable_comp_of_integrable hpi
  rw [integral_sub a b,hS', integral_indicator hS, eq, sub_self]

#print axioms proj_orthogonal
end
end Sym.Average

