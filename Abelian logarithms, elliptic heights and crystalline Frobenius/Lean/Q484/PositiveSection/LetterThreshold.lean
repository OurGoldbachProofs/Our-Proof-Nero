import Mathlib

namespace Q484.PositiveSection

theorem letterThreshold (J M : ℕ) (hm : 64 * (J+4) ≤ M) :
    let t := M / (64*(J+4))
    1 ≤ t ∧ 8 * (2+(4*t+1)*(J+3)) ≤ M := by
  intro t
  have ht : 1 ≤ t := Nat.div_pos hm (by positivity)
  refine ⟨ht, le_trans ?_ (Nat.div_mul_le_self M (64 * (J+4)))⟩
  change 8 * (2+(4*t+1)*(J+3)) ≤ t * (64 * (J+4))
  nlinarith [Nat.mul_le_mul_right J ht]

end Q484.PositiveSection
