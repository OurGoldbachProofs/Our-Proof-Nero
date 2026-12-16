import Mathlib

namespace Q484.Upper

/-- The unrounded error and the coefficient rounding error each use
half of the tolerance after summation over the wave indices. -/
theorem actualPrecision {waves d n U a P M T bits : ℕ} {B δ : ℝ}
    (hw : waves ≤ 2^U) (hd : d ≤ 2^(U/2))
    (hB₀ : 0 ≤ B) (hB : B ≤ (2 : ℝ)^a)
    (hδ : δ ≤ 1 / (2 : ℝ)^(P+U+2))
    (hT : U + (U/2+a+1)*n + 1 ≤ T)
    (hb : P+U+(2*U+2*M+T+1)+4 ≤ bits) :
    (waves : ℝ) * (δ + (2 / (2 : ℝ)^bits) * (((d : ℝ)*B+1)^n)) ≤ 1 / 2^(P+1) ∧
    (waves : ℝ) * (δ + (((d : ℝ)*B+1)^n)) ≤ 2^T ∧
    P+U+(2*U+2*M+T+1)+4 ≤ bits := by
  let L := (U/2+a+1)*n
  have hw' : (waves : ℝ) ≤ 2^U := by exact_mod_cast hw
  have hd' : (d : ℝ) ≤ 2^(U/2) := by exact_mod_cast hd
  have hpow : ((d : ℝ)*B+1)^n ≤ (2 : ℝ)^L := by
    unfold L
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have hone : (1 : ℝ) ≤ 2^(U/2+a) := one_le_pow₀ (by norm_num)
    have hm : (d : ℝ)*B ≤ (2 : ℝ)^(U/2+a) := by
      rw [pow_add]
      exact mul_le_mul hd' hB hB₀ (by positivity)
    rw [pow_succ, mul_two]
    exact add_le_add hm hone
  have hr : (2 / (2 : ℝ)^bits) * (((d : ℝ)*B+1)^n) ≤ 1 / 2^(P+U+2) := by
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_succ', ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold L
    omega
  refine ⟨?_, ?_, hb⟩
  · refine (mul_le_mul_of_nonneg_left (add_le_add hδ hr) (Nat.cast_nonneg waves)).trans ?_
    refine (mul_le_mul_of_nonneg_right hw' (by positivity)).trans ?_
    rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, show (1 : ℝ) + 1 = 2 by norm_num, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have hone : (1 : ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
    have hδ' : δ ≤ 2^L :=
      hδ.trans ((div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans hone)
    refine (mul_le_mul_of_nonneg_left (add_le_add hδ' hpow) (Nat.cast_nonneg waves)).trans ?_
    refine (mul_le_mul_of_nonneg_right hw' (by positivity)).trans ?_
    rw [← mul_two, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold L; omega)

/-- A single choice of T works for every word length at most U. -/
theorem actualPrecision_uniform {waves d n U a P M bits : ℕ} {B δ : ℝ}
    (hw : waves ≤ 2^U) (hd : d ≤ 2^(U/2)) (hn : n ≤ U)
    (hB₀ : 0 ≤ B) (hB : B ≤ (2 : ℝ)^a)
    (hδ : δ ≤ (2 : ℝ)^(-((P+U+2 : ℕ) : ℝ)))
    (hb : P+U+(2*U+2*M+(U+(U/2+a+1)*U+1)+1)+4 ≤ bits) :
    let T := U+(U/2+a+1)*U+1
    (waves : ℝ) * (δ + (2 / (2 : ℝ)^bits) * (((d : ℝ)*B+1)^n)) ≤ 1 / 2^(P+1) ∧
    (waves : ℝ) * (δ + (((d : ℝ)*B+1)^n)) ≤ 2^T ∧
    P+U+(2*U+2*M+T+1)+4 ≤ bits := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← one_div] at hδ
  exact actualPrecision hw hd hB₀ hB hδ
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _) _) hb

end Q484.Upper
