import Mathlib

namespace Q484.Katz
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem finite_invariants (W : WeierstrassCurve K)
    (h1 : ‖W.a₁‖ ≤ 1) (h2 : ‖W.a₂‖ ≤ 1) (h3 : ‖W.a₃‖ ≤ 1)
    (h4 : ‖W.a₄‖ ≤ 1) (h6 : ‖W.a₆‖ ≤ 1) :
    ‖W.c₄‖ ≤ 1 ∧ ‖W.c₆‖ ≤ 1 := by
  have add {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  have mul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  have pow {x : K} {n : ℕ} (hx : ‖x‖ ≤ 1) : ‖x ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  have nat (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact add ih (by simp)
  have c2 : ‖(2 : K)‖ ≤ 1 := by simpa using nat 2
  have c4 : ‖(4 : K)‖ ≤ 1 := by simpa using nat 4
  have c24 : ‖(24 : K)‖ ≤ 1 := by simpa using nat 24
  have c36 : ‖(36 : K)‖ ≤ 1 := by simpa using nat 36
  have c216 : ‖(216 : K)‖ ≤ 1 := by simpa using nat 216
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, sub_eq_add_neg]
  constructor
  all_goals repeat' first | assumption | rw [norm_neg] | apply add | apply mul | apply pow

end Q484.Katz
