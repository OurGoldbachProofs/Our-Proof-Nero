import Q484.Scales.Quotient
import Q484.Stopping.Labels
import Q484.Main.StageSequence

namespace Q484.Scales
open Q484.Main Q484.Stopping

theorem label_cost {κ : Type} [Fintype κ] [DecidableEq κ] {b d r j L m : ℕ}
    (hb : 0 < b) (hj : j < d) (hr : 6 * Fintype.card κ + 4 ≤ r)
    (hL : 0 < L) (hu : L ≤ 2 ^ (window b r j ^ 2))
    (hm : stageSize d (level b d r) j ≤ m) :
    L ≤ stageSize d (level b d r) (j + 1) ∧
      (frequencyLabels κ L).card * (stageSize d (level b d r) (j + 1)) ^ 12 ≤ m := by
  have hn : 1 ≤ level b d r := one_le_pow₀ (by decide)
  have hs := stageSize_ge d (level b d r) (j + 1) hn
  have hq := window_label_quotient hb hj.le 0 (Fintype.card κ) (by omega) hL hu hs
  rw [pow_zero, Nat.div_one] at hq
  have hp : 0 < (2 * L + 1) ^ Fintype.card κ := by positivity
  have ht : 0 < 2 ^ (window b r j ^ 2) := by positivity
  constructor
  · exact hu.trans ((Nat.le_mul_of_pos_left _ (pow_pos hp 2)).trans hq)
  · have hc : (frequencyLabels κ L).card ≤ stageSize d (level b d r) (j + 1) :=
      (frequencyLabels_card κ L).trans ((Nat.pow_le_pow_left (Nat.le_succ (2 * L)) _).trans
        ((show (2 * L + 1) ^ Fintype.card κ ≤ ((2 * L + 1) ^ Fintype.card κ) ^ 2 by
          simpa using Nat.pow_le_pow_right hp (show 1 ≤ 2 by decide)).trans
            ((Nat.le_mul_of_pos_right _ ht).trans hq)))
    rw [stageSize_step _ hj] at hm
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (hn.trans hs) (by decide : 12 + 1 ≤ 100)).trans hm

end Q484.Scales
