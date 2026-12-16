import Mathlib

namespace Q484.Tensor

theorem physicalHH {t W L : ℕ} {B : ℝ} (hB : 0 ≤ B) (hBW : B ≤ 2^W)
    (ht : t ≤ 2^L) : (t : ℝ)*B^(t-1) ≤ (2 : ℝ)^((L : ℝ)+W*t) := by
  have ht' : (t : ℝ) ≤ 2^L := by exact_mod_cast ht
  have hpow : B^(t-1) ≤ ((2 : ℝ)^W)^t :=
    (pow_le_pow_left₀ hB hBW _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le _ _))
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Nat.cast_mul,
    Real.rpow_natCast, Real.rpow_natCast, pow_mul]
  exact mul_le_mul ht' hpow (by positivity) (by positivity)

theorem physicalLoss {P W L k t b n : ℕ} {B lossExp prec massTerm : ℝ}
    (hB : 0 ≤ B) (hBW : B ≤ 2^W) (hn : n ≤ 2^L) (hk : lossExp ≤ k)
    (hp : ((P+2*L+k+W*t+3 : ℕ) : ℝ) ≤ prec) (hb : P+2*L+k+W*t+3 ≤ b)
    (hm : massTerm ≤ (2:ℝ)^(-(P:ℝ)-2)) :
    (2:ℝ)^(-prec+(L:ℝ)+lossExp+((L:ℝ)+W*t))+(n:ℝ)*(1/2^b)*B^t+massTerm ≤
      (2:ℝ)^(-(P:ℝ)) := by
  have hb' : ((P+2*L+k+W*t+3 : ℕ) : ℝ) ≤ b := by exact_mod_cast hb
  push_cast at hp hb'
  have h₁ : (2:ℝ)^(-prec+(L:ℝ)+lossExp+((L:ℝ)+W*t)) ≤ (2:ℝ)^(-(P:ℝ)-2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hn' : (n:ℝ) ≤ 2^L := by exact_mod_cast hn
  have h₂ : (n:ℝ)*(1/2^b)*B^t ≤ (2:ℝ)^(-(P:ℝ)-2) := by
    calc
      _ ≤ (2:ℝ)^L*(1/2^b)*(2^W)^t :=
        mul_le_mul (mul_le_mul_of_nonneg_right hn' (by positivity))
          (pow_le_pow_left₀ hB hBW t) (by positivity) (by positivity)
      _ = (2:ℝ)^((L:ℝ) + (-(b:ℝ)) + W*t) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
          Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
          ← Nat.cast_mul, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
          pow_mul, one_div]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) L]
  have h₃ : (2:ℝ)^(-(P:ℝ)-2) = (2:ℝ)^(-(P:ℝ))/4 := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
    norm_num
  linarith [show 0 ≤ (2:ℝ)^(-(P:ℝ)) by positivity]

end Q484.Tensor
