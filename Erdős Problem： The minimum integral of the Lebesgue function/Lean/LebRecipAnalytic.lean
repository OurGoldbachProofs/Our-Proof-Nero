import LebRecipRadius
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}
theorem reciprocal_trig (ρ t : ℝ) (_hr : 0 ≤ ρ) :
    2*ρ*|sin t| ≤ ‖1-((ρ:ℂ)*cis t)^2‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
  simp only [cis,Complex.exp_ofReal_mul_I, pow_two,Complex.sub_re, Complex.one_re,Complex.mul_re,
    Complex.sub_im, Complex.one_im, Complex.mul_im,Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
  linear_combination (norm := ring_nf) - (ρ^4*(sin t^2+cos t^2+1)-2*ρ^2) * (sin_sq_add_cos_sq t) + sq_nonneg (1-ρ^2)
  norm_num

theorem reciprocal_sqrt {A B U V D N : ℝ}
    (hn : 1 ≤ N) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ax : A ≤ 1600*N) (bx : B ≤ 1600*N)
    (_hu : 0 ≤ U) (hv : 0 ≤ V)
    (au : U - 9600/N^18 ≤ A) (bv : V - 3200/N^18 ≤ B)
    (hD : D^2 ≤ U*V) : D - 10000/N^8 ≤ √(A*B) := by
  have hn' : 0 < N := by linarith
  have bound := mul_le_mul (show U ≤ A+9600/N^18 by linarith)
    (show V ≤ B+3200/N^18 by linarith) hv (by positivity)
  have e : 3200/N^18 ≤ 3200*N := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ hn (n := 19), show N^19 = N*N^18 by ring]
  have left : 3200/N^18 * A ≤ 5120000/N^16 := by
    apply le_trans (mul_le_mul_of_nonneg_left ax (by positivity))
    field_simp
    nlinarith
  have right : 9600/N^18 * (B + 3200/N^18) ≤ 46080000/N^16 := by
    apply le_trans (mul_le_mul_of_nonneg_left (show B + 3200/N^18 ≤ 4800*N by linarith) (by positivity))
    field_simp
    nlinarith
  have main : D^2 ≤ A*B + (10000/N^8)^2 := by
    have l : 5120000/N^16 + 46080000/N^16 ≤ (10000/N^8)^2 := by field_simp; norm_num
    nlinarith only [hD,bound,left,right,l]
  suffices D ≤ √(A*B) + 10000/N^8 by linarith
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [main,Real.sq_sqrt (mul_nonneg ha hb),
    show 0 ≤ √(A*B)*(10000/N^8) by positivity]
end Leb
