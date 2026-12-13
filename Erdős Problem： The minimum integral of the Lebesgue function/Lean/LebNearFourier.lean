import LebNearMomSeries
open Real MeasureTheory
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}

private theorem moment_recover (x : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    ((-Complex.I * cis (n*t)) * momentCoeff x t (2*k+2)).re =
      ∑ j, quotient x j t * cos (2*((k:ℝ)+1)*(phi x j+t/2)) := by
  have e : -Complex.I * cis (n*t) * (Complex.I * cis (-(n*t))) = 1 := by
    have c : cis (n*t) * cis (-(n*t)) = 1 := by
      simp [cis, ← Complex.exp_add]
    calc
      _ = -(Complex.I ^ 2) * (cis (n*t) * cis (-(n*t))) := by ring
      _ = 1 := by simp [c]
  rw [momentCoeff, ← mul_assoc, e, one_mul, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have ce (s : ℝ) : cis s ^ (2*k+2) = cis (2*((k:ℝ)+1)*s) := by
    unfold cis
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [ce]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cis, Complex.exp_ofReal_mul_I_re]

theorem near_fourier (x : Fin n → ℝ) (t : ℝ)
    (hc : HasSum (fun k : ℕ => 1 / ((2*((k:ℝ)+1))^2-1)) (1/2 : ℝ))
    (hf : ∀ y : ℝ, HasSum (fun k : ℕ => (1-cos (2*((k:ℝ)+1)*y)) /
        ((2*((k:ℝ)+1))^2-1)) (π/4*|sin y|))
    (hm : (∑ j, quotient x j t) = 2 * sin (n*t))
    (hj : HasSum (fun k : ℕ => momentCoeff x t (2*k+2) /
        (((2*((k:ℝ)+1))^2-1:ℝ):ℂ)) (J x t)) :
    (∑ j, (w (phi x j + t/2) - a t) * quotient x j t) =
       2*(2/π - a t)*sin (n*t) -
       4/π * (sin (n*t) * (J x t).re + cos (n*t) * (J x t).im) := by
  have h1 := Complex.hasSum_re (hj.mul_left (-Complex.I * cis (n*t)))
  have h2 : HasSum (fun k : ℕ => ∑ j, quotient x j t *
        (cos (2*((k:ℝ)+1)*(phi x j+t/2)) / ((2*((k:ℝ)+1))^2-1)))
        (∑ j, quotient x j t * (1/2 - π/4*w (phi x j+t/2))) := by
    apply hasSum_sum
    intro j _
    apply HasSum.mul_left
    convert hc.sub (hf (phi x j + t/2)) using 1
    · ext k
      simp only [← sub_div, sub_sub_cancel]
    · rfl
  have h3 := h1.unique (a₂ := ∑ j, quotient x j t * (1/2 - π/4*w (phi x j+t/2))) (by
    convert h2 using 1
    ext k
    rw [← mul_div_assoc, Complex.div_ofReal_re, moment_recover, Finset.sum_div]
    simp only [mul_div_assoc])
  have re : ((-Complex.I * cis (n*t)) * J x t).re =
      sin (n*t) * (J x t).re + cos (n*t) * (J x t).im := by
    simp only [cis, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  rw [re] at h3
  have linear :
      (∑ j, quotient x j t * (1/2 - π/4*w (phi x j+t/2))) =
      (1/2 - π/4*a t) * ∑ j, quotient x j t -
      π/4 * ∑ j, (w (phi x j + t/2) - a t) * quotient x j t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [← h3.symm, linear, hm]
  generalize (∑ j, (w (phi x j + t/2) - a t) * quotient x j t) = z
  field_simp
  ring
#print axioms near_fourier
end Leb
