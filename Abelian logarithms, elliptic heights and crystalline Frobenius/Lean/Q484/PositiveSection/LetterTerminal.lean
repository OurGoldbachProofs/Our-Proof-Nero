import Q484.PositiveSection.LetterCostSmooth
import Q484.PositiveSection.LetterBallBudget
import Q484.PositiveSection.LetterDisc

namespace Q484.PositiveSection
open Q484.AddChange Q484.Scales Q484.Local Q484.Division Filter Module

theorem letterCeil {m : ℕ} {R : ℝ} (hm : 1 ≤ m) (hR : 2 ≤ R) (d C : ℕ)
    (hd : d+1 ≤ C) :
    (⌈(m:ℝ)*R^d⌉₊:ℝ) ≤ (m:ℝ)*R^C := by
  have hr : 1 ≤ R := by linarith
  have h := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ m by exact_mod_cast hm)
    (one_le_pow₀ hr (n := d))
  have h' := mul_le_mul_of_nonneg_left hR (zero_le_one.trans h)
  refine (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hd) (Nat.cast_nonneg m))
  rw [pow_succ]
  linarith only [h,h']

set_option maxHeartbeats 1000000 in
theorem letterTerminal (d k w a b n m₀ u e C d₀ t : ℕ) (hC : 41 ≤ C) (hd : d₀+2 ≤ C)
    {H M₁ A F : ℝ} (hH : 0 ≤ H) (hM : 1 ≤ M₁) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (Z : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let N := m ^ e
    let J := jetOrder m
    ∀ (aux : ℕ),
    let M := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let D := d * (M+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let Hrow := letterCost bits D a b J n k m₀ (Real.exp (A*M)) (F*precision 0 m aux)
      (1/R^u) M₁ (H*(1+Real.log N)+Real.log N) (H*(1+Real.log N))
    Hrow ≤ (m:ℝ) * R^(C+4) ∧
    ∀ (L : Type) [Field L] [NumberField L] (T : ℕ),
      (finrank ℚ L : ℝ) + rootDiscr L ≤ Z * (m:ℝ)^t → (T:ℝ) ≤ 4 * R^62 →
      ballThreshold L + T*Hrow ≤ (⌈(m:ℝ)*R^(C+100)⌉₊:ℝ) * Real.log 2 := by
  filter_upwards [letterCostSmooth d k w a b n m₀ u e C hH hM hA hF,
    letterBallBudget C, letterDisc Z t, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 2)] with m hs hb hdisc hm hr
  intro R N J aux M D bits Hrow
  change 2 ≤ R at hr
  have hR : 1 ≤ R := by linarith
  have hp : precision 0 m aux = (m:ℝ) := by simp [precision]
  have he : M = ⌈(m:ℝ)*R^(d₀+1)⌉₊ := by unfold M; rw [hp, Real.rpow_natCast]
  have hle : (m:ℝ) ≤ M := by
    rw [he]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hR)).trans (Nat.le_ceil _)
  have hu : Hrow ≤ (m:ℝ)*R^(C+4) :=
    hs M J (F*precision 0 m aux) (by rw [he]; exact letterCeil hm hr _ C hd) (letterCeil hm hr 40 C hC)
      (by rw [hp]; positivity) (by rw [hp]; exact mul_le_mul_of_nonneg_left hle hF)
  refine ⟨hu, ?_⟩
  intro L _ _ T hL hT
  exact hb T Hrow _ hT hu ((hdisc L hL).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hR)))

end Q484.PositiveSection

