import LebZeros
import LebClosed
open Real Filter
namespace Leb
def ChebyshevEstimate : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |integral (zeros n) - mainTerm n| ≤ C / n

def PartEstimate (part : ∀ {n : ℕ}, ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ x : Fin n → ℝ, Interior x → integral x ≤ 100 * Real.log n →
    part (delta M n) (zeros n) - C * rate n ≤ part (delta M n) x

def Comparison : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ,
    Good x → integral (zeros n) - C * rate n ≤ integral x

def MinimumEstimate : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |minimum n - mainTerm n| ≤ C * rate n

theorem eventually_log_large (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b)

theorem cheb_log (hcheb : ChebyshevEstimate) :
    ∀ᶠ n : ℕ in atTop, integral (zeros n) ≤ 100 * Real.log n := by
  obtain ⟨C,hC⟩ := hcheb
  filter_upwards [hC, eventually_ge_atTop 1, eventually_log_large (|constant|+|C|)] with n hn n1 hl
  have cast : (1:ℝ) ≤ n := by exact_mod_cast n1
  have err : C/(n:ℝ) ≤ |C| :=
    (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr
      (le_trans (le_abs_self C) (le_mul_of_one_le_right (abs_nonneg _) cast))
  have lead : 8 / π ^ 2 ≤ (8:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have ld := mul_le_mul_of_nonneg_right lead (show 0 ≤ Real.log n by exact Real.log_nonneg cast)
  unfold mainTerm at hn
  linarith [(abs_le.mp hn).2, le_abs_self constant, abs_nonneg constant, abs_nonneg C]

theorem comparison_of_parts (hcheb : ChebyshevEstimate)
    (split : ∀ {n : ℕ}, 2 ≤ n → ∀ {x : Fin n → ℝ}, Interior x →
      ∀ {d : ℝ}, 0 < d → integral x = near d x + far d x)
    (hne : PartEstimate @near) (hfa : PartEstimate @far) : Comparison := by
  obtain ⟨M,⟨A,hA⟩,⟨B,hB⟩,hM⟩ := (hne.and (hfa.and (eventually_gt_atTop 0))).exists
  refine ⟨|A+B|,?_⟩
  filter_upwards [hA,hB,cheb_log hcheb,eventually_ge_atTop 2,eventually_log_large 1] with
    n an bn hc hn hl
  have pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log n := by linarith
  have hd : 0 < delta M n := by unfold delta h; positivity
  intro x hx
  refine lower_bound_closed (fun y hy => ?_) hx
  have hr : 0 ≤ rate n := by unfold rate; positivity
  by_cases hi : integral y ≤ 100 * Real.log n
  · have bound := mul_le_mul_of_nonneg_right (le_abs_self (A+B)) hr
    linarith [an y hy hi,bn y hy hi,split hn hy hd,split hn (zeros_interior n) hd]
  · linarith [mul_nonneg (abs_nonneg (A+B)) hr]

theorem minimum_of_comparison (hcheb : ChebyshevEstimate) (hc : Comparison) :
    MinimumEstimate := by
  obtain ⟨C,hC⟩ := hcheb
  obtain ⟨D,hD⟩ := hc
  refine ⟨|C|+|D|,?_⟩
  filter_upwards [hC,hD,eventually_ge_atTop 1,eventually_log_large 1] with n hn cn hn1 hl
  obtain ⟨x,hx,e⟩ := minimum_attained n
  have err := cn x hx
  rw [e] at err
  have hn' : C / (n:ℝ) ≤ |C| * rate n := by
    rw [rate,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_trans (le_abs_self C)
      (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith))) (by positivity)
  have hr : 0 ≤ rate n := by unfold rate; positivity
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2,
    minimum_le_integral (zeros_interior n).good,
    mul_le_mul_of_nonneg_right (le_abs_self D) hr,mul_nonneg (abs_nonneg D) hr]
#print axioms comparison_of_parts
#print axioms minimum_of_comparison
end Leb
