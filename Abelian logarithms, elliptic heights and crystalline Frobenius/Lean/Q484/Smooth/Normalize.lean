import Q484.Smooth.Tail
import Q484.Smooth.Convolve

open MeasureTheory

namespace Q484.Smooth

noncomputable section

def centeredLength : Measure ℝ :=
  volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))

instance centeredLength_probability : IsProbabilityMeasure centeredLength where
  measure_univ := by
    unfold centeredLength
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    norm_num

def cosineMass (n : ℕ) : ℝ :=
  ∫ t, Real.cos (Real.pi * t) ^ (2 * n) ∂centeredLength

def cosineDensity (n : ℕ) (t : ℝ) : ℝ :=
  Real.cos (Real.pi * t) ^ (2 * n) / cosineMass n

lemma cosineMass_lower {n : ℕ} (hn : 1 ≤ n) :
    1 / (8 * Real.sqrt n) ≤ cosineMass n := by
  have h := cosine_integral_lower n hn
  rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at h
  exact h

lemma cosineMass_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cosineMass n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  exact lt_of_lt_of_le (by positivity) (cosineMass_lower hn)

lemma cosineDensity_integrable (n : ℕ) : Integrable (cosineDensity n) centeredLength := by
  have hc : Continuous (cosineDensity n) := by unfold cosineDensity; fun_prop
  exact (hc.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2) (μ := volume)).1

lemma cosineDensity_integral {n : ℕ} (hn : 1 ≤ n) :
    (∫ t, cosineDensity n t ∂centeredLength) = 1 := by
  unfold cosineDensity
  rw [integral_div]
  exact div_self (cosineMass_pos hn).ne'

lemma cosineDensity_nonneg {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : 0 ≤ cosineDensity n t := by
  unfold cosineDensity
  rw [pow_mul]
  exact div_nonneg (pow_nonneg (sq_nonneg _) _) (cosineMass_pos hn).le

lemma cosineDensity_tail {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᵐ t ∂centeredLength, δ ≤ |t| →
      cosineDensity n t ≤ 8 * Real.sqrt n * Real.exp (-(4 * δ ^ 2) * n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hmass := (div_le_iff₀ (by positivity : 0 < 8 * Real.sqrt n)).mp
    (cosineMass_lower hn)
  unfold centeredLength
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t
  intro ht h
  unfold cosineDensity
  apply (div_le_iff₀ (cosineMass_pos hn)).mpr
  refine (cosine_tail n hδ h (abs_le.mpr ⟨ht.1.le, ht.2⟩)).trans ?_
  calc
    _ = 1 * Real.exp (-(4 * δ ^ 2) * n) := (one_mul _).symm
    _ ≤ cosineMass n * (8 * Real.sqrt n) * Real.exp (-(4 * δ ^ 2) * n) :=
      mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le
    _ = _ := by ring

theorem corrected_cosine_bounds {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    correctedHalf centeredLength (cosineDensity n) δ false x +
      correctedHalf centeredLength (cosineDensity n) δ true x = 1 ∧
    ∀ b, 0 ≤ correctedHalf centeredLength (cosineDensity n) δ b x ∧
      |correctedHalf centeredLength (cosineDensity n) δ b x - halfIndicator b x| ≤
        8 * Real.sqrt n * Real.exp (-(4 * δ ^ 2) * n) :=
  correctedHalf_bounds (cosineDensity_integrable n) (cosineDensity_integral hn)
    (Filter.Eventually.of_forall (cosineDensity_nonneg hn)) (by positivity)
    (cosineDensity_tail hn hδ) x

end

end Q484.Smooth
