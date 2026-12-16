import Mathlib

namespace Q484.Local

/- Lines 897–908. The normalized chart section supplies u, hzero and hdef.
The underlying additive group consists of points of the vector extension. -/
variable {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E]
  (u : G → E) (hzero : u 0 = 0) {C : ℝ} (hc : 0 ≤ C)
  (hdef : ∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ C)
  (hultra : ∀ a b : E, ‖a + b‖ ≤ max ‖a‖ ‖b‖)

private theorem section_step (x : G) (n : ℕ) :
    u ((n + 1) • x) - (n + 1) • u x =
      (u (n • x + x) - (u (n • x) + u x)) + (u (n • x) - n • u x) := by
  rw [succ_nsmul, succ_nsmul]
  abel

include hzero hc hdef hultra in
theorem section_ultra_error (x : G) (n : ℕ) :
    ‖u (n • x) - n • u x‖ ≤ C := by
  induction n with
  | zero => simpa [hzero] using hc
  | succ n ih =>
    rw [section_step]
    exact (hultra _ _).trans (max_le (hdef _ _) ih)

include hzero hc hdef hultra in
theorem section_ultra_torsion (x : G) (n : ℕ) (hx : n • x = 0) :
    ‖n • u x‖ ≤ C := by
  simpa [hx, hzero] using section_ultra_error u hzero hc hdef hultra x n

variable (K : Type*) [NormedField K] [NormedSpace K E]

private theorem section_norm_nat (x : E) (n : ℕ) :
    ‖n • x‖ = ‖(n : K)‖ * ‖x‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul]

include hzero hc hdef hultra in
theorem section_unit_torsion (x : G) (n : ℕ) (hx : n • x = 0)
    (hn : ‖(n : K)‖ = 1) : ‖u x‖ ≤ C := by
  have h := section_ultra_torsion u hzero hc hdef hultra x n hx
  rwa [section_norm_nat K, hn, one_mul] at h

include hzero hc hdef hultra in
theorem section_ultra_division (x r : G) (n j : ℕ) (hx : n • x = j • r)
    (hn : 0 < ‖(n : K)‖) (hj : ‖(j : K)‖ ≤ 1) :
    ‖u x‖ ≤ max C ‖u r‖ / ‖(n : K)‖ := by
  have hr : ‖u (j • r)‖ ≤ max C ‖u r‖ := by
    have h := hultra (u (j • r) - j • u r) (j • u r)
    rw [sub_add_cancel] at h
    refine h.trans (max_le_max (section_ultra_error u hzero hc hdef hultra r j) ?_)
    rw [section_norm_nat K]
    exact mul_le_of_le_one_left (norm_nonneg _) hj
  rw [le_div_iff₀ hn, mul_comm, ← section_norm_nat K]
  have h := hultra (n • u x - u (n • x)) (u (n • x))
  rw [sub_add_cancel, norm_sub_rev] at h
  exact h.trans (max_le ((section_ultra_error u hzero hc hdef hultra x n).trans
    (le_max_left _ _)) (hx.symm ▸ hr : ‖u (n • x)‖ ≤ max C ‖u r‖))

include hzero hdef in
theorem section_arch_error (x : G) (n : ℕ) :
    ‖u (n • x) - n • u x‖ ≤ (n : ℝ) * C := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [section_step, Nat.cast_succ, add_mul, one_mul, add_comm (_ * C)]
    exact (norm_add_le _ _).trans (add_le_add (hdef _ _) ih)

include hzero hc hdef in
theorem section_arch_division [NormedSpace ℝ E] (x r : G) (n j : ℕ)
    (hx : n • x = j • r) (hn : 0 < n) (hj : j ≤ n) :
    ‖u x‖ ≤ C + (C + ‖u r‖) := by
  have hr := norm_add_le (u (j • r) - j • u r) (j • u r)
  rw [sub_add_cancel] at hr
  have hb := hr.trans (add_le_add (section_arch_error u hzero hdef r j) le_rfl)
  have h := norm_add_le (n • u x - u (n • x)) (u (n • x))
  rw [sub_add_cancel, norm_sub_rev] at h
  have ht := h.trans (add_le_add (section_arch_error u hzero hdef x n)
    (show ‖u (n • x)‖ ≤ (j : ℝ) * C + ‖j • u r‖ by rw [hx]; exact hb))
  simp only [section_norm_nat ℝ, Real.norm_natCast] at ht
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  rw [mul_add, mul_add]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact ht.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right hj' hc) (mul_le_mul_of_nonneg_right hj' (norm_nonneg _))))

end Q484.Local
