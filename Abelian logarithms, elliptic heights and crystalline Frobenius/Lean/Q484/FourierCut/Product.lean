import Mathlib

namespace Q484.FourierCut

/-- Single-axis derivative bound for the product in the Fourier cutoff. -/
theorem norm_iteratedDeriv_mul_le {q : ℕ} {f g : ℝ → ℂ} {x B R S : ℝ}
    (hf : ContDiffAt ℝ q f x) (hg : ContDiffAt ℝ q g x)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (bf : ∀ a ≤ q, ‖iteratedDeriv a f x‖ ≤ B * R ^ a)
    (bg : ∀ a ≤ q, ‖iteratedDeriv a g x‖ ≤ S ^ a) :
    ‖iteratedDeriv q (f * g) x‖ ≤ B * (R + S) ^ q := by
  rw [iteratedDeriv_mul hf hg, add_pow, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hiq : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (q.choose i : ℝ) * (B * R ^ i) * S ^ (q - i) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (bf i hiq) (Nat.cast_nonneg _))
        (bg _ (Nat.sub_le q i)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Q484.FourierCut
