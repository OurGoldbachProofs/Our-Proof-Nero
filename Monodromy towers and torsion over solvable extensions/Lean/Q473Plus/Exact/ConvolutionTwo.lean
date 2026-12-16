import Q473Plus.Exact.ExpConvolution

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A]

theorem convolution_zero (u v : ℕ → A) :
    orderedConvolution u v 0 = u 0 * v 0 := by
  simp [orderedConvolution]

theorem convolution_one (u v : ℕ → A) :
    orderedConvolution u v 1 = u 0 * v 1 + u 1 * v 0 := by
  unfold orderedConvolution
  rw [show (1 : ℕ) = 0 + 1 from rfl,Finset.Nat.sum_antidiagonal_succ]
  simp [add_comm]

theorem convolution_two (u v : ℕ → A) :
    orderedConvolution u v 2 = u 0 * v 2 + (u 1 * v 1 + u 2 * v 0) := by
  unfold orderedConvolution
  rw [show (2 : ℕ) = 1 + 1 from rfl,Finset.Nat.sum_antidiagonal_succ,
    show (1 : ℕ) = 0 + 1 from rfl,Finset.Nat.sum_antidiagonal_succ]
  simp [add_comm,add_left_comm,add_assoc]

theorem twiceHalf (x : A) : (2 : ℚ_[p])⁻¹ • x + (2 : ℚ_[p])⁻¹ • x = x := by
  rw [← two_smul ℚ_[p],smul_inv_smul₀ (by norm_num : (2 : ℚ_[p]) ≠ 0)]

theorem productSecond (x y : A) :
    orderedConvolution (expCoeffs p x) (expCoeffs p y) 2 =
      (2 : ℚ_[p])⁻¹ • (x*y-y*x) + (2 : ℚ_[p])⁻¹ • (x+y)^2 := by
  rw [convolution_two]
  norm_num [expCoeffs,Nat.factorial,pow_two,add_mul,mul_add,smul_add,smul_sub]
  simp only [one_div]
  conv_lhs => rw [← twiceHalf (p := p) (x*y)]
  abel

theorem commSecond (x y : A) :
    orderedConvolution (orderedConvolution
      (orderedConvolution (expCoeffs p x) (expCoeffs p y)) (expCoeffs p (-x)))
      (expCoeffs p (-y)) 2 = x*y-y*x := by
  simp only [convolution_two,convolution_one,convolution_zero]
  norm_num [expCoeffs,Nat.factorial,pow_two,add_mul,mul_add]
  simp only [one_div]
  have hx := twiceHalf (p := p) (x*x)
  have hy := twiceHalf (p := p) (y*y)
  apply sub_eq_zero.mp
  have h := sub_eq_zero.mpr (congrArg₂ (· + ·) hx hy)
  apply Eq.trans _ h
  abel

end Q473Plus.Exact
