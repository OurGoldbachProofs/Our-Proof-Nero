import Q484.Upper.RawPhaseHeight
namespace Q484.Upper

theorem boxRawPhaseHeight {s n κ m K : ℕ} {a b U P t : ℝ}
    (ht : 1 ≤ t) (hU : 0 ≤ U) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : (n:ℝ) ≤ 2^((m:ℝ)*t)) (ha' : a ≤ 2^((m:ℝ)*t)) (hb' : b ≤ 2^((m:ℝ)*t))
    (hs : (s:ℝ) ≤ 2^t) (hc : (κ:ℝ) ≤ 2^t) (hu : U ≤ 2^t) (hp : P ≤ 2^t)
    (hk : (K:ℝ) ≤ 2*m*t) :
    (n:ℝ)^2*a*b*max (2^((m:ℝ)*t)) ((max 1 ((s:ℝ) * max 1 ((κ:ℝ)*(U*P))))^K) ≤
      (2:ℝ)^(12*m*t^2) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ?_ (rawPhaseHeight ht hU hP ha hb hn ha' hb' hs hc hu hp hk)
  calc
    _ ≤ ((2:ℝ)^(m*t))^2 * 2^(m*t) * 2^(m*t) * 2^(m*t) := by gcongr
    _ = (2:ℝ)^(m*t + m*t + m*t + m*t + m*t) := by
      simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2), sq]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (m:ℝ)*t by positivity)]

end Q484.Upper
