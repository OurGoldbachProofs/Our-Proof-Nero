import Mathlib

namespace Q484.FourierCut

def massBits (s D M p h q r w : ℕ) : ℕ :=
  s * D + (p + h + q * M + 2 * r + 2) + w * D

theorem mass_bits {P H Q R W : ℝ} {p h q r w : ℕ} (s D M bits : ℕ)
    (hP : 0 ≤ P) (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hW : 1 ≤ W)
    (bp : P ≤ 2^p) (bh : H ≤ 2^h) (bq : Q ≤ 2^q) (br : R ≤ (r:ℝ)) (bw : W ≤ 2^w) :
    ((D:ℝ)+1)^s * (P * (H * Q^M) * Real.exp R + 2/2^bits) * W^D ≤
      2^massBits s D M p h q r w := by
  have hd : (D:ℝ)+1 ≤ 2^D := by
    exact_mod_cast (show D+1 ≤ 2^D from (Nat.lt_two_pow_self : D < 2^D))
  have he : Real.exp R ≤ (2:ℝ)^(2*r) := by
    refine (Real.exp_le_exp.mpr br).trans ?_
    rw [pow_mul, ← mul_one (r:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have ht : P * (H * Q^M) * Real.exp R ≤ (2:ℝ)^(p+h+q*M+2*r) := by
    rw [pow_add, pow_add, pow_add, pow_mul (2:ℝ) q M, mul_assoc ((2:ℝ)^p)]
    gcongr
  have ht' : 2 / (2:ℝ)^bits ≤ 2 := by
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hu : P * (H * Q^M) * Real.exp R + 2/2^bits ≤ (2:ℝ)^(p+h+q*M+2*r+2) := by
    rw [pow_add _ _ 2]
    linarith [show (1:ℝ) ≤ 2^(p+h+q*M+2*r) from one_le_pow₀ (by norm_num)]
  have hw : 0 ≤ W := le_trans zero_le_one hW
  unfold massBits
  rw [pow_add, pow_add, Nat.mul_comm s D, pow_mul (2:ℝ) D s, pow_mul (2:ℝ) w D]
  gcongr

theorem mass_bits_budget {P H Q R W : ℝ} {p h q u w d m : ℕ} (s D M bits : ℕ)
    (hP : 0 ≤ P) (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hW : 1 ≤ W)
    (bp : P ≤ 2^p) (bh : H ≤ 2^h) (bq : Q ≤ 2^q) (br : R ≤ 2^u) (bw : W ≤ 2^w)
    (bd : D ≤ 2^d) (bm : M ≤ 2^m) :
    ((D:ℝ)+1)^s * (P * (H * Q^M) * Real.exp R + 2/2^bits) * W^D ≤
      2^massBits s (2^d) (2^m) p h q (2^u) w := by
  refine (mass_bits (r := 2^u) s D M bits hP hH hQ hW bp bh bq (by simpa using br) bw).trans ?_
  unfold massBits
  gcongr
  norm_num

theorem coeff_mass_bits {σ F : Type*} [Fintype σ] [Field F] (f : MvPolynomial σ F)
    {P H Q R W : ℝ} {p h q r w : ℕ} (D M bits : ℕ)
    (hP : 0 ≤ P) (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hW : 1 ≤ W)
    (bp : P ≤ 2^p) (bh : H ≤ 2^h) (bq : Q ≤ 2^q) (br : R ≤ (r:ℝ)) (bw : W ≤ 2^w)
    (hf : ∀ τ : F →+* ℂ, (∑ j ∈ f.support, ‖τ (f.coeff j)‖) ≤
      ((D:ℝ)+1)^Fintype.card σ * (P * (H * Q^M) * Real.exp R + 2/2^bits)) :
    ∀ τ : F →+* ℂ, (∑ j ∈ f.support, ‖τ (f.coeff j)‖) * W^D ≤
      (2:ℝ)^massBits (Fintype.card σ) D M p h q r w := by
  intro τ
  exact (mul_le_mul_of_nonneg_right (hf τ) (pow_nonneg (zero_le_one.trans hW) _)).trans
    (mass_bits _ D M bits hP hH hQ hW bp bh bq br bw)

end Q484.FourierCut
