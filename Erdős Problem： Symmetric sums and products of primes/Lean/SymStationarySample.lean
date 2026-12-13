import SymBase
open MeasureTheory Filter
open scoped ENNReal Classical
namespace SymPrime
noncomputable section

def sample (N k : ℕ) (j : ℤ) := ((p ((k:ℤ)+j).toNat : ℝ) - p k) / Real.log N

theorem continuous_shift (n : ℤ) : Continuous (shift n) := by
  unfold shift
  fun_prop

theorem shift_comp (n m : ℤ) (ω : Ω) : shift n (shift m ω) = shift (n+m) ω := by
  ext j
  simp [shift,add_assoc]

theorem shift_zero (ω : Ω) : shift 0 ω = ω := by
  ext j
  simp [shift]

def sampleMeasure (N : ℕ) : Measure Ω :=
  (N:ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.Ico N (2*N), Measure.dirac (sample N k)

theorem sample_prob {N : ℕ} (h : 0 < N) : IsProbabilityMeasure (sampleMeasure N) := by
  constructor
  simp [sampleMeasure,  two_mul, ENNReal.inv_mul_cancel, h.ne']

def empirical (N : ℕ) : ProbabilityMeasure Ω :=
  if h : 0 < N then ⟨sampleMeasure N, sample_prob h⟩
  else ⟨Measure.dirac (sample N N),inferInstance⟩

theorem empirical_eq {N : ℕ} (h : 0 < N) :
    (empirical N : Measure Ω) = sampleMeasure N := by simp [empirical,h]

theorem empirical_integral {N : ℕ} (h : 0 < N) (f : Ω → ℝ) :
    (∫ ω, f ω ∂(empirical N : Measure Ω)) =
      (N:ℝ)⁻¹ * ∑ k ∈ Finset.Ico N (2*N), f (sample N k) := by
  rw [empirical_eq h,sampleMeasure,integral_smul_measure,integral_finsetSum_measure]
  · simp
  · intro k hk
    apply integrable_dirac
    simp

end
end SymPrime
