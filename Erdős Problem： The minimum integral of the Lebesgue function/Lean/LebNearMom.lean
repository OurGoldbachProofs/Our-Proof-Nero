import LebNearMomRot
import LebNearMomSeries
import LebNearMomZero
import LebReflectCircleDeriv
open Complex Finset
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}

private theorem mom_residue (hx : Interior x) (hn : 0<n) (t s : ℝ)
    (i j : Fin n × Bool) (he : phi x i = -phi x j) :
    F x (cis (phi x i + -t)) /
      ((cis (t/2) * s - cis (phi x i)) * (Fpoly x).derivative.eval (cis (phi x i))) =
      I * cis (-(n*t)) * ((quotient x j t : ℂ) / (1 - cis (phi x j + t/2) * s)) := by
  have h1 : p x (phi x i + -t) = p x (phi x j+t) := by
    rw [he,show -phi x j + -t = -(phi x j + t) by ring]; simp only [p,Real.cos_neg]
  have h2 : deriv (p x) (phi x i) = -deriv (p x) (phi x j) := by
    rw [p_deriv,p_deriv,he,Real.sin_neg,Real.cos_neg]; ring
  have h3 : cis (t/2) * s - cis (phi x i) =
      -cis (phi x i) * (1 - cis (phi x j + t/2) * s) := by
    rw [he,mom_add]
    linear_combination -cis (t/2) * (s:ℂ) * mom_cancel (phi x j)
  have h4 := Fpoly_deriv hx i
  rw [h2,ofReal_neg] at h4
  have h5 := (eq_div_iff (mul_ne_zero I_ne_zero (mom_ne (phi x i)))).mpr
    (by rw [mul_comm]; exact h4.symm :
     (Fpoly x).derivative.eval (cis (phi x i)) * (I * cis (phi x i)) =
       2 * cis (n * phi x i) * -↑(deriv (p x) (phi x j)))
  rw [F_cis hx hn,h1,h3,h5,mul_add,mul_neg,mom_add,quotient,ofReal_div]
  have u := mom_ne (phi x i)
  have v := mom_ne (n * phi x i)
  simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_neg]
  field_simp
  <;> ring

theorem partialFraction (hx : Interior x) (hn : 0<n) (t s : ℝ) (hs : |s| < 1) :
    G x t s = cis (-2*n*t) + I * cis (-(n*t)) *
      ∑ j, (quotient x j t : ℂ) / (1 - cis (phi x j + t/2) * s) := by
  rw [mom_fraction (cis_phi_inj hx) t s hs,mul_sum]
  congr 1
  let e : Equiv.Perm (Fin n × Bool) :=
    ⟨fun i => (i.1,!i.2),fun i => (i.1,!i.2),by simp [Function.LeftInverse],by simp [Function.RightInverse,Function.LeftInverse]⟩
  apply Fintype.sum_equiv e
  intro i
  apply mom_residue hx hn
  cases i with
  | mk k b => cases b <;> simp [phi,e]

theorem sumQuotient (hx : Interior x) (hn : 0<n) (t : ℝ) :
    (∑ j, quotient x j t) = 2 * Real.sin (n*t) :=
  sumQuotient_of_fraction x t (partialFraction hx hn t 0 (by simp))

theorem momentCoeff_even (hx : Interior x) (hn : 0<n) (t s : ℝ) (hs : |s| < 1) :
    HasSum (fun k : ℕ => momentCoeff x t (2*k+2) * (s:ℂ)^(2*k+2))
      ((G x t s + G x t (-s))/2-1) :=
  momentCoeff_even_of_fraction (partialFraction hx hn t) s hs

theorem momentCoeff_series (hx : Interior x) (hn : 0<n) (t s : ℝ) (hs : |s| < 1) :
    HasSum (fun k : ℕ => ((if k = 0 then cis (-2*n*t) else 0) + momentCoeff x t k) * (s:ℂ)^k)
      (G x t s) :=
  momentCoeff_series_of_fraction (partialFraction hx hn t) s hs
#print axioms partialFraction
#print axioms sumQuotient
#print axioms momentCoeff_series
end Leb
