import Mathlib

/-! Half-circle tests in the bit extraction paragraph of Q484, line 524.
The integrating probability measure is intended to be length on (-1/2,1/2].
The estimates use only normalization and the pointwise tail bound. -/
open MeasureTheory

namespace Q484.Smooth

noncomputable section

def halfIndicator (b : Bool) (x : ℝ) : ℝ :=
  if Int.fract x < 1/2 then (if b then 0 else 1) else (if b then 1 else 0)

def awayFromHalfJumps (δ x : ℝ) : Prop :=
  δ ≤ Int.fract x ∧ δ ≤ |Int.fract x - 1/2| ∧ Int.fract x ≤ 1 - δ

def halfConvolution (μ : Measure ℝ) (K : ℝ → ℝ) (b : Bool) (x : ℝ) : ℝ :=
  ∫ t, K t * halfIndicator b (x - t) ∂μ

noncomputable def correctedHalf (μ : Measure ℝ) (K : ℝ → ℝ) (δ : ℝ)
    (b : Bool) (x : ℝ) : ℝ := by
  classical
  exact if awayFromHalfJumps δ x then halfConvolution μ K b x else halfIndicator b x

lemma halfIndicator_cases (b : Bool) (x : ℝ) :
    halfIndicator b x = 0 ∨ halfIndicator b x = 1 := by
  cases b <;> unfold halfIndicator <;> split <;> simp

lemma halfIndicator_sum (x : ℝ) : halfIndicator false x + halfIndicator true x = 1 := by
  unfold halfIndicator
  split <;> simp

lemma halfIndicator_shift {δ x t : ℝ} (b : Bool) (hx : awayFromHalfJumps δ x)
    (ht : |t| < δ) : halfIndicator b (x - t) = halfIndicator b x := by
  obtain ⟨hl, hm, hr⟩ := hx
  obtain ⟨htl, htr⟩ := abs_lt.mp ht
  have hfloor : ⌊x - t⌋ = ⌊x⌋ := by
    unfold Int.fract at hl hr
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  have hf : Int.fract (x - t) = Int.fract x - t := by
    unfold Int.fract
    rw [hfloor]
    ring
  unfold halfIndicator
  rw [hf]
  rcases le_abs.mp hm with h | h
  · rw [ite_eq_right (by linarith : ¬ Int.fract x - t < 1 / 2),
        ite_eq_right (by linarith : ¬ Int.fract x < 1 / 2)]
  · rw [ite_eq_left (by linarith : Int.fract x - t < 1 / 2),
        ite_eq_left (by linarith : Int.fract x < 1 / 2)]

variable {μ : Measure ℝ} {K : ℝ → ℝ} {δ ε : ℝ}

lemma halfIndicator_measurable (b : Bool) : Measurable (halfIndicator b) := by
  unfold halfIndicator Int.fract
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_lt _ measurable_const
  fun_prop

lemma halfIntegrable (hK : Integrable K μ) (b : Bool) (x : ℝ) :
    Integrable (fun t => K t * halfIndicator b (x - t)) μ := by
  have hm : Measurable (fun t : ℝ => halfIndicator b (x - t)) :=
    (halfIndicator_measurable b).comp (measurable_const.sub measurable_id)
  apply hK.norm.mono' (hK.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with t
  rcases halfIndicator_cases b (x - t) with h | h <;> simp [h]

lemma halfConvolution_nonneg (hpos : ∀ᵐ t ∂μ, 0 ≤ K t) (b : Bool) (x : ℝ) :
    0 ≤ halfConvolution μ K b x := by
  apply integral_nonneg_of_ae
  filter_upwards [hpos] with t ht
  exact mul_nonneg ht (by rcases halfIndicator_cases b (x - t) with h | h <;> simp [h])

lemma halfConvolution_sum (hK : Integrable K μ) (hn : (∫ t, K t ∂μ) = 1) (x : ℝ) :
    halfConvolution μ K false x + halfConvolution μ K true x = 1 := by
  unfold halfConvolution
  rw [← integral_add (halfIntegrable hK false x) (halfIntegrable hK true x)]
  simp_rw [← mul_add, halfIndicator_sum, mul_one]
  exact hn

variable [IsProbabilityMeasure μ]

lemma halfConvolution_error (hK : Integrable K μ) (hn : (∫ t, K t ∂μ) = 1)
    (hpos : ∀ᵐ t ∂μ, 0 ≤ K t) (he : 0 ≤ ε)
    (htail : ∀ᵐ t ∂μ, δ ≤ |t| → K t ≤ ε)
    (b : Bool) {x : ℝ} (hx : awayFromHalfJumps δ x) :
    |halfConvolution μ K b x - halfIndicator b x| ≤ ε := by
  have hdiff : Integrable (fun t => K t * halfIndicator b (x - t) -
      K t * halfIndicator b x) μ :=
    (halfIntegrable hK b x).sub (hK.mul_const (halfIndicator b x))
  have hbound : ∀ᵐ t ∂μ, |K t * halfIndicator b (x - t) - K t * halfIndicator b x| ≤ ε := by
    filter_upwards [hpos, htail] with t hp ht
    rcases lt_or_ge |t| δ with h | h
    · simpa [halfIndicator_shift b hx h] using he
    · have hk := ht h
      rcases halfIndicator_cases b (x - t) with a | a <;>
        rcases halfIndicator_cases b x with c | c <;>
        simp [a, c, abs_of_nonneg hp, he, hk]
  have h := integral_mono_ae hdiff.abs (integrable_const ε) hbound
  have h' := abs_integral_le_integral_abs.trans h
  simp only [integral_sub (halfIntegrable hK b x)
    (hK.mul_const (halfIndicator b x)), integral_mul_const, hn, one_mul] at h'
  simpa [halfConvolution] using h'

theorem correctedHalf_bounds (hK : Integrable K μ) (hn : (∫ t, K t ∂μ) = 1)
    (hpos : ∀ᵐ t ∂μ, 0 ≤ K t) (he : 0 ≤ ε)
    (htail : ∀ᵐ t ∂μ, δ ≤ |t| → K t ≤ ε) (x : ℝ) :
    correctedHalf μ K δ false x + correctedHalf μ K δ true x = 1 ∧
    ∀ b, 0 ≤ correctedHalf μ K δ b x ∧
      |correctedHalf μ K δ b x - halfIndicator b x| ≤ ε := by
  classical
  by_cases hx : awayFromHalfJumps δ x
  · simp only [correctedHalf, ite_eq_left hx]
    exact ⟨halfConvolution_sum hK hn x, fun b =>
      ⟨halfConvolution_nonneg hpos b x, halfConvolution_error hK hn hpos he htail b hx⟩⟩
  · simp only [correctedHalf, ite_eq_right hx]
    refine ⟨halfIndicator_sum x, fun b => ⟨?_, by simpa using he⟩⟩
    rcases halfIndicator_cases b x with h | h <;> simp [h]

end

end Q484.Smooth
