import LebExamplesDyadic
import LebExamplesConstant
open Real Filter
open scoped Real BigOperators Topology
noncomputable section
namespace Leb.Examples

/-- The extremal change in the value of the interpolant under coordinatewise perturbations. -/
theorem lebesgue_as_maximum {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    IsGreatest {v : ℝ | ∃ d : Fin n → ℝ, (∀ i, |d i| ≤ 1) ∧
      |∑ i, d i * basis x i y| = v} (lebesgue x y) := by
  constructor
  · refine ⟨fun i => if 0 ≤ basis x i y then 1 else -1,?_,?_⟩
    · intro i
      dsimp only
      split <;> norm_num
    · have h : ∀ i, (if 0 ≤ basis x i y then (1:ℝ) else -1) * basis x i y = |basis x i y| := by
        intro i
        split
        · next hp => rw [one_mul,abs_of_nonneg hp]
        · next hm => rw [neg_one_mul,abs_of_neg (not_le.mp hm)]
      simp_rw [h]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · rintro v ⟨d,hd,rfl⟩
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd i)

theorem two_area {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    integral (two b) - minimum 2 = (1-b)^2/b := by
  rw [two_integral hb hb',minimum_two]
  field_simp
  ring

theorem two_gain : minimum 2 < integral (zeros 2) := by
  rw [← sub_pos,two_penalty,sub_pos,lt_div_iff₀ (by positivity)]
  have h : Real.sqrt 2 < 3/2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

theorem accumulated_bounds : -0.58305 < constant - 2 ∧ constant - 2 < -0.58295 := by
  constructor <;> linarith [constant_bounds.1,constant_bounds.2]

theorem accumulated_sum (asymptotic : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    |minimum n - mainTerm n| ≤ C * rate n) :
    (∑' m : ℕ, (minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2)) = constant - 2 ∧
    |(∑' m : ℕ, (minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2)) + 0.5830| < 0.00005 := by
  rw [(dyadic_sum asymptotic).tsum_eq,abs_lt]
  exact ⟨rfl,by linarith [accumulated_bounds.1],by linarith [accumulated_bounds.2]⟩

#print axioms lebesgue_as_maximum
#print axioms two_area
#print axioms two_gain
#print axioms accumulated_sum
end Leb.Examples
