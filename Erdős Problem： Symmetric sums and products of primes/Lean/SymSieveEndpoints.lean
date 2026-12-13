import Mathlib

open Finset Filter
namespace SymPrime.Sieve
noncomputable section

def lo (N : ℕ) (x t : ℝ) := ⌊(x-t)*Real.log N⌋₊
def hi (N : ℕ) (x t : ℝ) := ⌊(x+t)*Real.log N⌋₊ + 1

theorem mem_box {N d : ℕ} {x t : ℝ} (hN : 1 < N)
    (h : |(d:ℝ)/Real.log N - x| < t) : d ∈ Ico (lo N x t) (hi N x t) := by
  have hp := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  obtain ⟨left,right⟩ := abs_lt.mp h
  apply mem_Ico.mpr
  constructor
  · have le : (x-t)*Real.log N ≤ d := (le_div_iff₀ hp).mp (by linarith)
    simpa [lo] using Nat.floor_mono le
  · unfold hi
    apply Nat.lt_succ_of_le
    exact Nat.le_floor ((div_le_iff₀ hp).mp (by linarith))

private theorem box_width {N : ℕ} (x t : ℝ) (h : 1 ≤ t * Real.log N) :
    ((hi N x t - lo N x t : ℕ) : ℝ) ≤ 4 * t * Real.log N := by
  by_cases le : lo N x t ≤ hi N x t
  · rw [Nat.cast_sub le]
    unfold lo hi
    push_cast
    have l := Nat.lt_floor_add_one ((x-t)*Real.log N)
    by_cases pos : 0 ≤ (x+t)*Real.log N
    · have u := Nat.floor_le pos
      linarith
    · rw [Nat.floor_of_nonpos (le_of_not_ge pos),Nat.cast_zero]
      have hn : 0 ≤ (⌊(x-t)*Real.log N⌋₊ : ℝ) := by positivity
      linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le), Nat.cast_zero]
    linarith

theorem endpoints {r : ℕ} (_hr : 0 < r) (x : Fin r → ℝ) (t : ℝ) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℕ, ∀ᶠ N : ℕ in atTop, ∃ X : ℕ, T ≤ X ∧
      ∀ i, hi N (x i) t ≤ X ∧
        (((hi N (x i) t - lo N (x i) t : ℕ) : ℝ) + ε * X) ≤ 5*t*Real.log N := by
  let M := (∑ i, |x i|) + t + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hMp : 0 < M := zero_lt_one.trans_le hM
  refine ⟨t/(M+1),by positivity,?_⟩
  intro T
  have growth : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually (eventually_ge_atTop 1),
    growth.eventually (eventually_ge_atTop (T:ℝ)),
    growth.eventually (eventually_ge_atTop (1/t))] with N h1 hT htN
  have hlog : 0 ≤ Real.log N := zero_le_one.trans h1
  have wide : 1 ≤ t * Real.log N := by
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp htN
  refine ⟨⌊M * Real.log N⌋₊ + 1,?_,?_⟩
  · apply Nat.le_succ_of_le
    exact Nat.le_floor (hT.trans (le_mul_of_one_le_left hlog hM))
  intro i
  constructor
  · apply Nat.add_le_add_right
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_right _ hlog
    have hi : |x i| ≤ ∑ j, |x j| := single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    unfold M
    linarith [le_abs_self (x i)]
  · have small : t/(M+1) * ((⌊M * Real.log N⌋₊ + 1 : ℕ) : ℝ) ≤ t * Real.log N := by
      apply le_trans (b := t/(M+1) * ((M+1)*Real.log N))
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        push_cast
        linarith [Nat.floor_le (mul_nonneg hMp.le hlog)]
      · rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith [box_width (x i) t wide]

#print axioms endpoints
#print axioms mem_box
end
end SymPrime.Sieve

