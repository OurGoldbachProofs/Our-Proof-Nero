import Q484.Local.Torsion

namespace Q484.AddSection

variable {G L : Type*} [AddCommGroup G] [NormedField L]

private theorem iterate_step (u : G → L) (x : G) (w : L) (n : ℕ) :
    u ((n + 1) • x) - (n + 1) • w =
      (u (n • x + x) - (u (n • x) + w)) + (u (n • x) - n • w) := by
  rw [succ_nsmul, succ_nsmul]
  abel

private theorem iterate_norm (z : L) (n : ℕ) :
    ‖n • z‖ = ‖(n : L)‖ * ‖z‖ := by
  rw [nsmul_eq_mul, norm_mul]

section Ultra
variable [IsUltrametricDist L] (u : G → L) (hzero : u 0 = 0)
  {C : ℝ} (hc : 0 ≤ C) (hdef : ∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ C)
  (x : G) (w : L) (hw : ∀ y : G, ‖u (y + x) - (u y + w)‖ ≤ C)

include hzero hc hw in
theorem iterate_ultra_error (n : ℕ) : ‖u (n • x) - n • w‖ ≤ C := by
  induction n with
  | zero => simpa [hzero] using hc
  | succ n ih =>
    rw [iterate_step]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw _) ih)

include hzero hc hw in
theorem iterate_torsion (n : ℕ) (hx : n • x = 0) : ‖n • w‖ ≤ C := by
  simpa [hx, hzero] using iterate_ultra_error u hzero hc x w hw n

include hzero hc hdef hw in
theorem iterate_ultra [CharZero L] (r : G) (n j : ℕ) (hn : 0 < n)
    (hx : n • x = j • r) : ‖w‖ ≤ max C ‖u r‖ / ‖(n : L)‖ := by
  have hr : ‖u (j • r)‖ ≤ max C ‖u r‖ := by
    have h := IsUltrametricDist.norm_add_le_max (u (j • r) - j • u r) (j • u r)
    rw [sub_add_cancel] at h
    refine h.trans (max_le_max (Q484.Local.section_ultra_error u hzero hc hdef
      IsUltrametricDist.norm_add_le_max r j) ?_)
    rw [iterate_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one L j)
  have hn' : 0 < ‖(n : L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
  rw [le_div_iff₀ hn', mul_comm, ← iterate_norm]
  have h := IsUltrametricDist.norm_add_le_max (n • w - u (n • x)) (u (n • x))
  rw [sub_add_cancel, norm_sub_rev] at h
  exact h.trans (max_le ((iterate_ultra_error u hzero hc x w hw n).trans
    (le_max_left _ _)) (by rw [hx]; exact hr))

end Ultra

theorem iterate_arch (u : G → ℂ) (hzero : u 0 = 0) {C : ℝ} (hc : 0 ≤ C)
    (hdef : ∀ x y, ‖u (x + y) - (u x + u y)‖ ≤ C)
    (x : G) (w : ℂ) (hw : ∀ y : G, ‖u (y + x) - (u y + w)‖ ≤ C)
    (r : G) (n j : ℕ) (hn : 0 < n) (hx : n • x = j • r) (hj : j ≤ n) :
    ‖w‖ ≤ C + (C + ‖u r‖) := by
  have herr (m : ℕ) : ‖u (m • x) - m • w‖ ≤ (m : ℝ) * C := by
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      rw [iterate_step, Nat.cast_succ, add_mul, one_mul, add_comm (_ * C)]
      exact (norm_add_le _ _).trans (add_le_add (hw _) ih)
  have hr := norm_add_le (u (j • r) - j • u r) (j • u r)
  rw [sub_add_cancel] at hr
  have hb := hr.trans (add_le_add (Q484.Local.section_arch_error u hzero hdef r j) le_rfl)
  have h := norm_add_le (n • w - u (n • x)) (u (n • x))
  rw [sub_add_cancel, norm_sub_rev] at h
  have ht := h.trans (add_le_add (herr n)
    (show ‖u (n • x)‖ ≤ (j : ℝ) * C + ‖j • u r‖ by rw [hx]; exact hb))
  simp only [iterate_norm, Complex.norm_natCast] at ht
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  rw [mul_add, mul_add]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact ht.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right hj' hc) (mul_le_mul_of_nonneg_right hj' (norm_nonneg _))))

end Q484.AddSection
