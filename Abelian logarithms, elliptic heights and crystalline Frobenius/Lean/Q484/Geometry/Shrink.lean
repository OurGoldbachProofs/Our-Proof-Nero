import Mathlib

namespace Q484.Geometry

variable {G K V : Type*} [AddCommGroup G] [NormedField K]
  [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]

theorem shrink_step (t : G → V) (p : ℕ) (C : ℝ) (x : G)
    (herr : ‖t (p • x) - (p : K) • t x‖ ≤ C * ‖t x‖ ^ 2)
    (hsmall : C * ‖t x‖ ≤ ‖(p : K)‖) :
    ‖t (p • x)‖ ≤ ‖(p : K)‖ * ‖t x‖ := by
  have h := IsUltrametricDist.dist_triangle_max (t (p • x)) ((p : K) • t x) 0
  rw [dist_zero_right, dist_zero_right, dist_eq_norm_sub, norm_smul] at h
  refine h.trans (max_le (herr.trans ?_) le_rfl)
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

/-- Quadratic remainder and smallness imply the geometric estimate even without
assuming strict contraction. For norm p below one the bound tends to zero. -/
theorem shrink_pow (t : G → V) (U : AddSubgroup G) (p : ℕ) (C : ℝ)
    (herr : ∀ y ∈ U, ‖t (p • y) - (p : K) • t y‖ ≤ C * ‖t y‖ ^ 2)
    (hsmall : ∀ y ∈ U, C * ‖t y‖ ≤ ‖(p : K)‖)
    (x : G) (hx : x ∈ U) (k : ℕ) :
    ‖t ((p ^ k) • x)‖ ≤ ‖(p : K)‖ ^ k * ‖t x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy := U.nsmul_mem hx (p ^ k)
    rw [pow_succ' p, mul_smul, pow_succ' ‖(p : K)‖, mul_assoc]
    exact (shrink_step t p C _ (herr _ hy) (hsmall _ hy)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

end Q484.Geometry
