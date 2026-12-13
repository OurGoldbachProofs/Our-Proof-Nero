import LebReflectCircle
import LebReflectNodal
open Complex Polynomial
noncomputable section
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}
theorem cis_phi_inj (hx : Interior x) : Function.Injective (fun j => cis (phi x j)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have hr := congrArg Complex.re e
  simp only [cis,exp_ofReal_mul_I_re,cos_phi hx] at hr
  have eq : i = j := hx.1 hr
  subst j
  have hi := congrArg Complex.im e
  simp only [cis,exp_ofReal_mul_I_im] at hi
  have h := sin_phi_ne hx (i,true)
  cases b <;> cases c <;> simp [phi] at * <;> grind
theorem F_cis (hx : Interior x) (hn : 0<n) (t : ℝ) :
    F x (cis t) = 2 * cis (n*t) * ↑(p x t) := by
  have ht : (cis t)^2 + 1 = 2 * (Real.cos t : ℂ) * cis t := by
    rw [ofReal_cos,Complex.cos,cis,neg_mul,exp_neg]
    have h := exp_ne_zero ((t : ℂ) * I)
    field_simp
  have hc : cis (n*t) = (cis t)^n := by
    simp only [cis,ofReal_mul,ofReal_natCast,mul_assoc,exp_nat_mul]
  have eq : (2 : ℂ)^n = 2 * 2^(n-1) := by
    conv => lhs; rw [← Nat.succ_pred_eq_of_pos hn,pow_succ']
    rfl
  rw [F_quad,hc]
  calc
    _ = ∏ j, ((2 * cis t) * ((Real.cos t : ℂ) - x j)) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [Real.cos_arccos (hx.2 j).1.le (hx.2 j).2.le]
      linear_combination ht
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        p,nodal,ofReal_mul,ofReal_pow,ofReal_ofNat,ofReal_prod,ofReal_sub,eq]
      ring
theorem Fpoly_deriv (hx : Interior x) (j : Fin n × Bool) :
    2 * cis (n * phi x j) * ↑(deriv (p x) (phi x j)) =
    I * cis (phi x j) * (Fpoly x).derivative.eval (cis (phi x j)) := by
  have hcis (t : ℝ) : HasDerivAt cis (cis t * I) t := by
    simpa [cis] using! ((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp
  have he : ((fun z => (Fpoly x).eval z) ∘ cis) =
      fun t : ℝ => 2 * cis (n*t) * ↑(p x t) := by
    funext t
    exact (Fpoly_eval x _).trans (F_cis hx (Nat.zero_le j.1.val |>.trans_lt j.1.isLt) t)
  have hd := ((Fpoly x).hasDerivAt (cis (phi x j))).scomp _ (hcis (phi x j))
  rw [he] at hd
  have h := hd.unique (((((hcis (n * phi x j)).scomp (phi x j)
    ((hasDerivAt_id' (phi x j)).const_mul (n : ℝ))).const_mul (2 : ℂ))).mul
    (p_hasDerivAt x (phi x j)).ofReal_comp)
  simp only [Function.comp_apply,p_phi hx,ofReal_zero,mul_zero,zero_add,smul_eq_mul] at h
  rw [← h]
  ring
#print axioms Fpoly_deriv
end Leb
