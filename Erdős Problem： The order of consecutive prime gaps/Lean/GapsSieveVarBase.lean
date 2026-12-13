import Mathlib
namespace Gaps.Sieve
noncomputable section

def varA (K : ℕ) : ℝ := 66 * K * Real.log K
def varG (K : ℕ) (t : ℝ) : ℝ := 1 / (1 + varA K * t)

theorem varA_nonneg (K : ℕ) : 0 ≤ varA K := by
  rcases K.eq_zero_or_pos with rfl|h
  · simp [varA]
  have : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast h)
  unfold varA
  positivity

theorem varG_continuousOn (K : ℕ) (s : ℝ) : ContinuousOn (varG K) (Set.Icc 0 s) := by
  apply continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  intro x hx
  exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (varA_nonneg K) hx.1)).ne'

end
end Gaps.Sieve
