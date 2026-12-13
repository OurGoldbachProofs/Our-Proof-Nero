import Mathlib
open Filter
namespace Gaps.Density

theorem asymptotic_window {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (K Y : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∃ y : ℕ, Y ≤ y ∧ 0 < y ∧ 0 < Real.log N ∧
      (y:ℝ) ≤ Real.log N ∧ (y:ℝ) < α * Real.log N ∧ η * Real.log N ≤ (y:ℝ) ∧
      b * ((y:ℝ)/Real.log N)^(K+1) ≤ a/2 * ((y:ℝ)/Real.log N)^K := by
  let c := min 1 (min (α / 2) (a / 2 / b))
  have hc : 0 < c := by unfold c; positivity
  have h1 : c ≤ 1 := min_le_left _ _
  have h2 : c ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : c ≤ a / 2 / b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c/2,by positivity,?_⟩
  have t : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (((Y:ℝ)+2)/c))] with n hn
  change ((Y:ℝ)+2)/c ≤ Real.log n at hn
  have hl : 0 < Real.log n := lt_of_lt_of_le (by positivity) hn
  have big : (Y:ℝ)+2 ≤ c * Real.log n := (div_le_iff₀' hc).mp hn
  let y := ⌊c * Real.log n⌋₊
  have low : c * Real.log n < (y:ℝ) + 1 := Nat.lt_floor_add_one _
  have high : (y:ℝ) ≤ c * Real.log n := Nat.floor_le (by positivity)
  refine ⟨y,?_,?_,hl,?_,?_,?_,?_⟩
  · exact_mod_cast (show (Y:ℝ) ≤ y by linarith)
  · exact_mod_cast (show (0:ℝ) < y by linarith)
  · exact high.trans (mul_le_of_le_one_left hl.le h1)
  · exact high.trans_lt (mul_lt_mul_of_pos_right (by linarith : c < α) hl)
  · linarith
  · have rat : (y:ℝ)/Real.log n ≤ c := (div_le_iff₀ hl).mpr high
    have bound := (le_div_iff₀' hb).mp (rat.trans h3)
    rw [pow_succ, mul_comm (_ ^ K), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
#print axioms asymptotic_window
end Gaps.Density
