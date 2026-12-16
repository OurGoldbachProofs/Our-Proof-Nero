import Q484.Signed.CMMarkFactorial
import Q484.Quant.Loss
import Q484.Local.Factorial

namespace Q484.Signed
open PowerSeries

variable {F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base c : ℕ} {P : PowerSeries F} {R : ℝ}

theorem CMFactorial.receive (σ : F →+* K) (hP : CMFactorial base c P)
    (hr : 0 ≤ R) (hR : R * (p : ℝ)^c ≤ ‖(base : K)‖) (n : ℕ) :
    ‖σ (coeff n P)‖ * R^n ≤ 1 := by
  let f : F →ₐ[ℤ] K := { σ with commutes' := fun z => by simp }
  have h := Q484.Quant.integral_norm_le_one ((hP n).map f)
  change ‖σ _‖ ≤ 1 at h
  simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow] at h
  have hn : 0 < ‖((c*n).factorial : K)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hf := Q484.Local.local_inverse_factorial_le p K (c*n)
  rw [norm_inv] at hf
  have hr' : R^n ≤ ‖(base : K)‖^n * ‖((c*n).factorial : K)‖ := by
    rw [← div_le_iff₀ hn, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hf (pow_nonneg hr n)).trans
      (by rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hR _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)).trans h

end Q484.Signed
