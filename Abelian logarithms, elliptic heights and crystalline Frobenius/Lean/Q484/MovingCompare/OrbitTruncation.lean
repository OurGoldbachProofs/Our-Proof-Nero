import Q484.Scales.PaperDefs

namespace Q484.MovingCompare
open Q484.Scales

theorem orbit_truncation {m D d : ℕ} {R : ℝ} (hm : 1 ≤ m) (hr : 32 ≤ R) :
    let W := (m:ℝ)*R^d
    let M := ⌈precision 0 m D * R ^ ((d+2:ℕ):ℝ)⌉₊
    (1/2:ℝ)^(M/8) ≤ 2^(-2*(W*R)) := by
  intro W M
  have h1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (one_le_pow₀ (by linarith))
  have hp : 1 ≤ W*R := one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hM : W*R*R ≤ M := by
    apply le_trans _ (Nat.le_ceil (precision 0 m D * R ^ ((d+2:ℕ):ℝ)))
    rw [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast,pow_succ,pow_succ,
      ← mul_assoc,← mul_assoc]

  have hfloor : M ≤ 8*(M/8)+7 := by omega
  have hn : (M:ℝ) ≤ 8*((M/8:ℕ):ℝ)+7 := by exact_mod_cast hfloor
  have h : 2*(W*R) ≤ ((M/8:ℕ):ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hr (zero_le_one.trans hp),hM,hn,hp]
  rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h])

end Q484.MovingCompare
