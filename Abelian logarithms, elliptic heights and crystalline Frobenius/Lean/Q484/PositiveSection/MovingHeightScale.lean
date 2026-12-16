import Mathlib

namespace Q484.PositiveSection

theorem movingHeightScale (S K : ℝ) (X Y degree v n : ℕ) (H : ℝ)
    (hs : 1 ≤ S) (hk : 16 ≤ K) (hx : (X : ℝ) ≤ Real.exp (S*K))
    (hy : (Y : ℝ) ≤ K) (hd : (degree : ℝ) ≤ S*K) (hv : (v : ℝ) ≤ K)
    (hn : (n : ℝ) ≤ K) (hh : H ≤ S*K^10) :
    (n * ((max 1 Y : ℕ) * (H + Real.log (((degree : ℝ)+1)^v)) +
      Real.log (max 1 (X : ℝ) * (((Y * degree : ℕ) : ℝ)+1)^v)) : ℝ) ≤ S*K^18 := by
  have hs0 : 0 ≤ S := zero_le_one.trans hs
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 ≤ K := zero_le_one.trans hk1
  have mono {i j : ℕ} (h : i ≤ j) : S*K^i ≤ S*K^j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 h) hs0
  have logBound (x : ℝ) (hx0 : 0 ≤ x) (hx2 : x ≤ S*K^2) :
      Real.log ((x+1)^v) ≤ S*K^10 := by
    rw [Real.log_pow]
    have hlog : Real.log (x+1) ≤ x := by
      simpa using Real.log_le_sub_one_of_pos (show 0 < x+1 by positivity)
    calc
      _ ≤ K * (S*K^2) := mul_le_mul hv (hlog.trans hx2) (Real.log_nonneg (by linarith))
        (by positivity)
      _ = S*K^3 := by ring
      _ ≤ _ := mono (by decide)
  have hsk : S*K ≤ S*K^2 := by simpa using mono (show 1 ≤ 2 by decide)
  have hfirst := logBound degree (Nat.cast_nonneg _) (hd.trans hsk)
  have hsecond := logBound (↑(Y * degree) : ℝ) (Nat.cast_nonneg _) (by
    rw [Nat.cast_mul]
    exact (mul_le_mul hy hd (Nat.cast_nonneg _) hk0).trans_eq (by ring))
  have hmax : (↑(max 1 Y) : ℝ) ≤ K := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hk1 hy
  have hX : Real.log (max 1 (X : ℝ)) ≤ S*K^10 := by
    have hmx : max 1 (X : ℝ) ≤ Real.exp (S*K) :=
      max_le (Real.one_le_exp (by positivity)) hx
    refine (Real.log_le_log (by positivity) hmx).trans ?_
    rw [Real.log_exp]
    exact hsk.trans (mono (by decide))
  rw [Real.log_mul (by positivity) (by positivity)]
  have hleft := mul_le_mul_of_nonneg_left (add_le_add hh hfirst)
    (Nat.cast_nonneg (max 1 Y) : (0 : ℝ) ≤ _)
  have hleft' := hleft.trans (mul_le_mul_of_nonneg_right hmax (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add hleft' (add_le_add hX hsecond))
    (Nat.cast_nonneg n : (0 : ℝ) ≤ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  calc
    _ = 2 * (S*K^12) + 2 * (S*K^11) := by ring
    _ ≤ 4 * (S*K^12) := by linarith [mono (show 11 ≤ 12 by decide)]
    _ ≤ K * (S*K^12) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = S*K^13 := by ring
    _ ≤ _ := mono (by decide)

#print axioms movingHeightScale
end Q484.PositiveSection
