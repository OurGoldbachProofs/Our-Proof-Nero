import SymMidpointLeft
import SymMidpointInterface
open MeasureTheory Filter Finset
open scoped Topology ENNReal
namespace Sym.Midpoint
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω]
theorem corrZero_of_harmonic (P : Measure Ω) [IsFiniteMeasure P]
    (shift : ℤ → Ω → Ω) (ms : ∀ n, Measurable (shift n))
    {m : ℕ} (theta : Fin m → AddCircle (1:ℝ)) (χ : (Fin m → AddCircle (1:ℝ)) → ℝ)
    {U : Set (Fin m → AddCircle (1:ℝ))} (nn : ∀ t, 0 ≤ χ t)
    (out : ∀ t, t ∉ U → χ t = 0) (le : ∀ t, χ t ≤ 1)
    (f : Ω → ℝ) {E A B C : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) (sub : B ⊆ E)
    (ineq : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, 2*f y < f x + f z)
    (hs : ∀ᵐ y ∂P, y ∈ E → (∑' n : ℕ, if n • theta ∈ U ∧ 0 < n ∧
      2*f y < f (shift (-(n:ℤ)) y) + f (shift n y) then (n:ℝ≥0∞)⁻¹ else 0) < ∞) :
    CorrZero P shift theta χ A B C := by
  let S (n : ℕ) := (shift (-(n:ℤ)) ⁻¹' A) ∩ B ∩ (shift (n:ℤ) ⁻¹' C)
  have sm (n : ℕ) : MeasurableSet (S n) :=
    ((ha.preimage (ms _)).inter hb).inter (hc.preimage (ms _))
  let g (n : ℕ) := (S n).indicator (fun _ => χ (n • theta))
  have gm (n : ℕ) : Measurable (g n) := measurable_const.indicator (sm n)
  have gb (n : ℕ) (x : Ω) : |g n x| ≤ 1 := by
    by_cases h : x ∈ S n
    · simpa [g,h,abs_of_nonneg (nn _)] using le (n • theta)
    · simp [g,h]
  have eq (n : ℕ) : (∫ x, g n x ∂P) = χ (n • theta) * P.real (S n) := by
    unfold g
    rw [integral_indicator (sm n),setIntegral_const,smul_eq_mul,mul_comm]
  unfold CorrZero
  change Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ range N, χ (n • theta) * P.real (S n)) atTop (𝓝 0)
  simp_rw [← eq]
  apply harmonic_integral g gm gb
  filter_upwards [hs] with y hy
  by_cases he : y ∈ E
  · have ht := ENNReal.summable_toReal (hy he).ne
    apply Summable.of_norm_bounded_eventually ht
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |g n y| / ((n:ℝ)+1))]
    by_cases h : y ∈ S n ∧ n • theta ∈ U
    · have hh := ineq _ h.1.1.1 _ h.1.1.2 _ h.1.2
      rw [if_pos ⟨h.2,hn,hh⟩, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
      exact (div_le_div_of_nonneg_right (gb n y) (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
    · have hz : g n y = 0 := by
        by_cases hm : y ∈ S n
        · simp [g,hm,out _ (fun hu => h ⟨hm,hu⟩)]
        · simp [g,hm]
      simp only [hz,abs_zero,zero_div]
      exact ENNReal.toReal_nonneg
  · have hz : ∀ n, g n y = 0 := fun n => Set.indicator_of_notMem
      (fun h : y ∈ S n => he (sub h.1.2)) _
    simp [hz]
#print axioms corrZero_of_harmonic
end Sym.Midpoint
