import Mathlib

namespace Q484.Geometry

variable {G K V : Type*} [AddGroup G] [NormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]

/-- The ultrametric inequality keeps the quadratic defect independent
of the number of summands. -/
theorem nsmul_quadratic_defect
    (ultra : ∀ a b : V, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (integral : ∀ m : ℕ, ‖(m : K)‖ ≤ 1)
    (U : AddSubgroup G) (t : G → V) {C : ℝ} (hC : 0 ≤ C)
    (defect : ∀ a ∈ U, ∀ b ∈ U,
      ‖t (a + b) - (t a + t b)‖ ≤ C * max ‖t a‖ ‖t b‖ ^ 2)
    {x : G} (hx : x ∈ U) (small : C * ‖t x‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ‖t (n • x) - (n : K) • t x‖ ≤ C * ‖t x‖ ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simpa using (mul_nonneg hC (sq_nonneg ‖t x‖))
  | succ n _ ih =>
    have hb : ‖t (n • x)‖ ≤ ‖t x‖ := by
      have h := ultra (t (n • x) - (n : K) • t x) ((n : K) • t x)
      rw [sub_add_cancel] at h
      refine h.trans (max_le (ih.trans ?_) ?_)
      · rw [sq, ← mul_assoc]
        exact mul_le_of_le_one_left (norm_nonneg _) small
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (integral n)
    have hd := defect (n • x) (U.nsmul_mem hx n) x hx
    rw [max_eq_right hb] at hd
    rw [succ_nsmul, Nat.cast_succ, add_smul, one_smul]
    have h := (ultra _ _).trans (max_le hd ih)
    convert h using 2
    abel

end Q484.Geometry
