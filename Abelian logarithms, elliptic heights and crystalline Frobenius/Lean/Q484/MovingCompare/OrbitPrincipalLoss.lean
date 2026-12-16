import Q484.MovingCompare.OrbitLetterLoss

namespace Q484.MovingCompare

theorem orbit_principal_loss {u dim len P : ℕ} {W B δ precision : ℝ}
    (hu : 1 ≤ u) (hlen : len ≤ u) (hw : 1 ≤ W)
    (hdim : (dim:ℝ) ≤ 2^W) (hB : 1 ≤ B) (hsize : B+δ ≤ 2^W)
    (hd : 0 ≤ δ) (herr : δ ≤ 2^(-2*precision))
    (hp : 100*(u:ℝ)*W ≤ precision) (hP : ((P+u+2:ℕ):ℝ) ≤ precision) :
    (dim:ℝ)^len * ((len+1:ℕ):ℝ) * (B+δ)^len * δ ≤ 1 / (2:ℝ)^(P+u+2) := by
  have hdim' : ((max dim 1:ℕ):ℝ) ≤ 2^W := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hdim (Real.one_le_rpow (by norm_num) (by linarith))
  obtain ⟨α,C,D,he,_,hc,ha,hs,_,hD⟩ := orbit_letter_loss hw
    (show (1:ℝ) ≤ u by exact_mod_cast hu) hdim' (by linarith : 1 ≤ B+δ) hsize hd herr hp
  have hd1 : (1:ℝ) ≤ ((max dim 1:ℕ):ℝ) := by exact_mod_cast le_max_right dim 1
  have hc1 : 1 ≤ ((max dim 1:ℕ):ℝ)*2*C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 (by norm_num)) hc
  have haD := (le_mul_of_one_le_left ha hc1).trans hs
  refine le_trans ?_ ((he len (Nat.cast_le.mpr hlen)).trans (haD.trans (hD.trans ?_)))
  · have hb : 0 ≤ B+δ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg dim)
        (Nat.cast_le.mpr (le_max_left dim 1)) len) (Nat.cast_nonneg _))
      (pow_nonneg hb len)) hd
  · have h0 := (Nat.cast_nonneg (α := ℝ) (P+u+2)).trans hP
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h0,hP])

end Q484.MovingCompare
