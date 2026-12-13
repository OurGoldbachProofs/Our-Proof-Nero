import LebNearMom
open Complex Finset
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}

/-- The continuation of the rotated quotient to the complex unit disc. -/
def diskG (x : Fin n → ℝ) (t : ℝ) (s : ℂ) := F x (cis (-(t/2)) * s) / F x (cis (t/2) * s)
theorem diskG_real (x : Fin n → ℝ) (t s : ℝ) : diskG x t s = G x t s := rfl

private theorem disk_fraction (hu : Function.Injective (fun i => cis (phi x i))) (t : ℝ) (s : ℂ) (hs : ‖s‖ < 1) :
    diskG x t s = cis (-2*n*t) +
      ∑ i, F x (cis (phi x i + -t)) /
      ((cis (t/2) * s - cis (phi x i)) * (Fpoly x).derivative.eval (cis (phi x i))) := by
  have hz : ∀ i, cis (t/2) * s ≠ cis (phi x i) := by
    intro i e
    have h := congrArg norm e
    simp only [norm_mul,cis,norm_exp_ofReal_mul_I,one_mul] at h
    linarith
  unfold diskG
  rw [show cis (-(t/2)) * (s:ℂ) = cis (-t) * (cis (t/2) * s) by
    rw [← mul_assoc,← mom_add]; congr 2; ring]
  rw [mom_expand, mul_div_assoc]
  unfold F
  rw [ratioFraction hu (fun i => cis t * cis (phi x i)) _ hz,mul_add,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_div_assoc,Fpoly_deriv_prod,← mom_expand, mom_add,mul_comm (cis (phi x i))]
  rfl
private theorem disk_residue (hx : Interior x) (hn : 0<n) (t : ℝ) (s : ℂ)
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
theorem disk_partialFraction (hx : Interior x) (hn : 0<n) (t : ℝ) (s : ℂ) (hs : ‖s‖ < 1) :
    diskG x t s = cis (-2*n*t) + I * cis (-(n*t)) *
      ∑ j, (quotient x j t : ℂ) / (1 - cis (phi x j + t/2) * s) := by
  rw [disk_fraction (cis_phi_inj hx) t s hs,mul_sum]
  congr 1
  let e : Equiv.Perm (Fin n × Bool) :=
    ⟨fun i => (i.1,!i.2),fun i => (i.1,!i.2),by simp [Function.LeftInverse],by simp [Function.RightInverse,Function.LeftInverse]⟩
  apply Fintype.sum_equiv e
  intro i
  apply disk_residue hx hn
  cases i with
  | mk k b => cases b <;> simp [phi,e]


/-- The series on the entire open unit disc, with coefficients given by
the signed trigonometric moments. -/
theorem disk_series (hx : Interior x) (hn : 0<n) (t : ℝ) (s : ℂ) (hs : ‖s‖ < 1) :
    HasSum (fun k : ℕ => ((if k = 0 then cis (-2*n*t) else 0) + momentCoeff x t k) * s^k)
      (diskG x t s) := by
  rw [disk_partialFraction hx hn t s hs]
  exact fraction_series (fun j => cis (phi x j + t/2))
    (fun j => (quotient x j t : ℂ)) (fun _ => Complex.norm_exp_ofReal_mul_I _)
    (Complex.I * cis (-(n*t))) (cis (-2*n*t)) hs

theorem disk_moment (x : Fin n → ℝ) (t : ℝ) (k : ℕ) (hk : 0 < k) :
    (∑ j, cis (k * (phi x j + t/2)) * (quotient x j t : ℂ)) =
      -I * cis (n*t) * ((if k = 0 then cis (-2*n*t) else 0) + momentCoeff x t k) := by
  rw [ite_eq_right hk.ne',zero_add,momentCoeff,← mul_assoc]
  have one : -I * cis (n*t) * (I * cis (-(n*t))) = 1 := by
    linear_combination mom_cancel (n*t) - (cis (n*t)*cis (-(n*t))) * Complex.I_sq
  rw [one,one_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]
  unfold cis
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

#print axioms disk_series
#print axioms disk_moment
end Leb
