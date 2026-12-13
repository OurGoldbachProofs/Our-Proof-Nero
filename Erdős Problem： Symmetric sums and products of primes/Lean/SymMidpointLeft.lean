import Mathlib
open MeasureTheory Filter Finset
open scoped Topology
namespace Sym.Midpoint

theorem harmonic_cesaro (f : ℕ → ℝ)
    (h : Summable fun n : ℕ => |f n| / ((n : ℝ) + 1)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ range N, f n) atTop (𝓝 0) := by
  let a (N n : ℕ) := if n < N then (N:ℝ)⁻¹ * f n else 0
  have ha (n : ℕ) : Tendsto (fun N => a N n) atTop (𝓝 0) := by
    apply Tendsto.congr' (f₁ := fun N : ℕ => (N:ℝ)⁻¹ * f n)
    · filter_upwards [eventually_gt_atTop n] with N hn
      simp [a,hn]
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (f n)
  have hb (N n : ℕ) : ‖a N n‖ ≤ |f n| / ((n : ℝ) + 1) := by
    unfold a
    split
    · next hn =>
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg N), ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast hn)
    · rw [norm_zero]; positivity
  have ht := tendsto_tsum_of_dominated_convergence h ha (Eventually.of_forall hb)
  have eq (N : ℕ) : ∑' n, a N n = (N:ℝ)⁻¹ * ∑ n ∈ range N, f n := by
    rw [tsum_eq_sum (s := range N) (fun n hn => by simp [a, show ¬ n < N by simpa using hn]), Finset.mul_sum]
    exact sum_congr rfl fun n hn => if_pos (mem_range.mp hn)
  simpa only [eq,tsum_zero] using ht

theorem chooseWeight {X : Type*} [MetricSpace X] [Zero X] {U : Set X} (hu : IsOpen U)
    (hz : (0:X) ∈ U) :
    ∃ χ : X → ℝ, Continuous χ ∧ (∀ t, 0 ≤ χ t) ∧ 0 < χ 0 ∧
      (∀ t, t ∉ U → χ t = 0) ∧ ∀ t, χ t ≤ 1 := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hu 0 hz
  refine ⟨fun x => min 1 (max 0 (r - dist x 0)), by fun_prop,fun x =>
    le_min zero_le_one (le_max_left _ _), ?_,?_,fun _ => min_le_left _ _⟩
  · simp [hr]
  · intro t ht
    have le : r ≤ dist t 0 := not_lt.mp fun h => ht (sub h)
    simp [max_eq_left (sub_nonpos.mpr le)]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem harmonic_integral (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n))
    (bound : ∀ n ω, |f n ω| ≤ 1)
    (hs : ∀ᵐ ω ∂μ, Summable fun n : ℕ => |f n ω| / ((n : ℝ) + 1)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ range N, ∫ ω, f n ω ∂μ) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (f n) μ :=
    (integrable_const (μ := μ) (1:ℝ)).mono' (hf n).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa using bound n ω)
  let g (N : ℕ) (ω : Ω) := (N : ℝ)⁻¹ * ∑ n ∈ range N, f n ω
  have hg (N : ℕ) : Integrable (g N) μ :=
    (integrable_finsetSum _ (fun n _ => hi n)).const_mul _
  have hb (N : ℕ) (ω : Ω) : ‖g N ω‖ ≤ (1 : ℝ) := by
    by_cases hn : N = 0
    · simp [hn,g]
    rw [Real.norm_eq_abs]
    unfold g
    rw [abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg _),← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun n _ => bound n ω)).trans (by simp))
  have hzero : ∀ᵐ ω ∂μ, Tendsto (fun N => g N ω) atTop (𝓝 0) :=
    hs.mono fun ω h => harmonic_cesaro (fun n => f n ω) h
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (hg n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) hzero
  have eq (N : ℕ) : (∫ ω, g N ω ∂μ) = (N:ℝ)⁻¹ * ∑ n ∈ range N, ∫ ω, f n ω ∂μ := by
    unfold g
    rw [integral_const_mul,integral_finsetSum _ fun i _ => hi i]
  simpa only [eq,integral_zero] using h
#print axioms harmonic_integral
end Sym.Midpoint
