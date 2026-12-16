import Q484.MovingCompare.RoundAssignData

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Real Q484.Criterion
open scoped Classical

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

noncomputable def assigned_mono {s d t A ρ : ℕ} {I H : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] {φ : SiteTensor s d t → ℝ} {a : ℝ}
    {cost cost' : ℕ → ℝ} (v : AssignedSystem φ a cost I H A ρ)
    (ha : 0 < a) (h : ∀ i, i ≤ s → cost i ≤ cost' i) :
    AssignedSystem φ a cost' I H A ρ := by
  have bound (i : ℕ) (hi : i ≤ s) :
      exp (cost i * log 2 / a) ≤ exp (cost' i * log 2 / a) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h i hi) (log_nonneg (by norm_num))) ha.le)
  exact { v with
    step := fun j U D B hD hB =>
      (v.step j U D B hD hB).trans (bound j.rev.val j.rev.isLt.le)
    last := fun M R L => (v.last M R L).trans (bound s le_rfl) }

end Q484.MovingCompare
