import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
namespace SymTransfer
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem marks (T : ℤ → X → X) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    {B : ℝ≥0∞} (hB : B < ∞)
    (h : ∀ x, (∑' n : ℕ, if x ∈ A n then (n:ℝ≥0∞)⁻¹ else 0) ≤ B) :
    ∀ᵐ x ∂μ, (∑' n : ℕ, if T n x ∈ A n ∨ T (-(n:ℤ)) x ∈ A n then (n:ℝ≥0∞)⁻¹ else 0) < ∞ := by
  let f (n : ℕ) (x : X) := if x ∈ A n then (n:ℝ≥0∞)⁻¹ else 0
  have mf : ∀ n, Measurable (f n) := fun n => measurable_const.ite (hA n) measurable_const
  have bound : (∫⁻ x, ∑' n, f n x ∂μ) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => B) h) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hB (measure_lt_top μ _)
  have shifted (j : ℕ → ℤ) : ∀ᵐ x ∂μ, (∑' n, f n (T (j n) x)) < ∞ := by
    have hm : ∀ n, Measurable (fun x => f n (T (j n) x)) := fun n => (mf n).comp (hT (j n)).measurable
    apply ae_lt_top (by simp_rw [ENNReal.tsum_eq_iSup_sum]; exact Measurable.iSup fun s => Finset.measurable_fun_sum s (fun i _ => hm i))
    rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
    rw [lintegral_tsum (fun i => (mf i).aemeasurable)] at bound
    convert bound.ne using 2
    exact funext fun i => (hT (j i)).lintegral_comp (mf i)
  filter_upwards [shifted (fun n => n),shifted (fun n => -(n:ℤ))] with x a b
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨a,b⟩)
  rw [← tsum_add]
  apply tsum_le_tsum
  intro n
  unfold f
  dsimp only
  split
  · next h =>
      rcases h with h|h
      · rw [if_pos h]; exact le_self_add
      · rw [if_pos h]; exact le_add_self
  · exact zero_le

theorem large_cover (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (mon : Monotone A) (h : ∀ᵐ x ∂μ, ∃ n, x ∈ A n) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ n, μ (A n)ᶜ < δ := by
  have t := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => (A n)ᶜ)
    (fun n => (hA n).compl.nullMeasurableSet) (fun _ _ h => compl_subset_compl.mpr (mon h))
    ⟨0, measure_ne_top _ _⟩
  have hz : μ (⋂ n, (A n)ᶜ) = 0 := by
    rw [ae_iff] at h
    convert h using 2
    ext x; simp
  rw [hz] at t
  exact (t.eventually (gt_mem_nhds hd)).exists

theorem large_uniform {f : X → ℝ≥0∞} (hf : Measurable f) (h : ∀ᵐ x ∂μ, f x < ∞)
    {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ (B : ℕ) (G : Set X), MeasurableSet G ∧ μ Gᶜ < δ ∧ ∀ x ∈ G, f x ≤ B := by
  let A := fun n : ℕ => {x | f x ≤ n}
  have m : ∀ n, MeasurableSet (A n) := fun n => measurableSet_le hf measurable_const
  obtain ⟨n,hn⟩ := large_cover (μ := μ) A m (fun i j hij x hx =>
    le_trans (show f x ≤ (i:ℝ≥0∞) from hx) (Nat.cast_le.mpr hij)) (by
      filter_upwards [h] with x hx
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hx.ne
      exact ⟨n,hn.le⟩) hd
  exact ⟨n,A n,m n,hn,fun x hx => hx⟩

#print axioms marks
end SymTransfer
