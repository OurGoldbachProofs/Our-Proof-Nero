import LebNearBase
import LebNearMomGeom
noncomputable section
namespace Leb
variable {n : ℕ}

def momentCoeff (x : Fin n → ℝ) (t : ℝ) (k : ℕ) :=
  Complex.I * cis (-(n*t)) * ∑ j, (quotient x j t : ℂ) * cis (phi x j + t/2)^k

private theorem cis_unit_mom (t : ℝ) : ‖cis t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

theorem momentCoeff_bound (x : Fin n → ℝ) (t : ℝ) :
    ∃ C : ℝ, ∀ k : ℕ, ‖momentCoeff x t (2*k+2)‖ ≤ C := by
  refine ⟨∑ j, |quotient x j t|,fun k => ?_⟩
  rw [momentCoeff, norm_mul, norm_mul, Complex.norm_I, cis_unit_mom, one_mul, one_mul]
  refine le_trans (norm_sum_le _ _) ?_
  simp only [norm_mul, norm_pow, cis_unit_mom, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, le_refl]

variable {x : Fin n → ℝ} {t : ℝ}
  (frac : ∀ s : ℝ, |s| < 1 → G x t s = cis (-2*n*t) +
    Complex.I * cis (-(n*t)) * ∑ j, (quotient x j t : ℂ) / (1 - cis (phi x j + t/2) * s))
include frac

theorem momentCoeff_even_of_fraction (s : ℝ) (hs : |s| < 1) :
    HasSum (fun k : ℕ => momentCoeff x t (2*k+2) * (s:ℂ)^(2*k+2))
      ((G x t s + G x t (-s))/2-1) := by
  have nz : F x 0 ≠ 0 := by
    unfold F
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by simp [cis, Complex.exp_ne_zero]
  have zero : G x t 0 = 1 := by simp [G,div_self nz]
  rw [frac 0 (by simp)] at zero
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, div_one] at zero
  rw [frac s hs, frac (-s) (by simpa using hs), Complex.ofReal_neg]
  have h := even_fraction_series (fun j => cis (phi x j + t/2))
    (fun j => (quotient x j t : ℂ)) (fun _ => cis_unit_mom _)
    (Complex.I * cis (-(n*t))) (cis (-2*n*t)) (s := (s:ℂ)) (by simpa using hs)
  rw [zero] at h
  exact h

theorem momentCoeff_series_of_fraction (s : ℝ) (hs : |s| < 1) :
    HasSum (fun k : ℕ => ((if k = 0 then cis (-2*n*t) else 0) + momentCoeff x t k) * (s:ℂ)^k)
      (G x t s) := by
  rw [frac s hs]
  exact fraction_series (fun j => cis (phi x j + t/2))
    (fun j => (quotient x j t : ℂ)) (fun _ => cis_unit_mom _)
    (Complex.I * cis (-(n*t))) (cis (-2*n*t)) (by simpa using hs)
#print axioms momentCoeff_even_of_fraction
#print axioms momentCoeff_series_of_fraction
end Leb
