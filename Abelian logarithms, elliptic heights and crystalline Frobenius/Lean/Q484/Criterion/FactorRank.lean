import Q484.Local.WholeRank

namespace Q484.Criterion
open Q484.Local

theorem factorRank {I F K : Type} [Fintype I] [DecidableEq I] [Field F] [Field K]
    (π : Equiv.Perm I) (σ : F →+* K) (Z : Matrix I I F)
    (original : Matrix I I K) (corr : Matrix I I F) :
    (Z.map σ - original * (waveShear π corr).map σ).rank ≤
      (Z.map σ - original).rank + (1 - corr).rank := by
  have h := whole_error_rank σ π Z corr original original
  rw [mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel] at h
  exact h

end Q484.Criterion
