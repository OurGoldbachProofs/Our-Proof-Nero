import LebRecipFirstPhase
import LebReflectCircleDeriv
open Real MeasureTheory Polynomial
namespace Leb
theorem first_bound {n : ℕ} {x : Fin n → ℝ} (hx : Interior x) (hn : 2 ≤ n)
    {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1) (θ : ℝ) :
    ‖(1-(ρ * cis θ)^2)*F x (ρ * cis θ)‖/π - 6*massA x * ρ^(2*n-2)/(1-ρ) ≤
      smooth ρ (density x) θ := by
  let P : Polynomial ℂ := (1-X^2)*Fpoly x*C (Complex.I/4)
  have hd : P.natDegree ≤ 2*(n+1) := by
    apply natDegree_mul_le.trans
    have hh : (1-X^2 : Polynomial ℂ).natDegree ≤ 2 :=
      natDegree_sub_le _ _ |>.trans (by simp)
    have hm : ((1-X^2)*Fpoly x).natDegree ≤ (1-X^2 : Polynomial ℂ).natDegree + (Fpoly x).natDegree := natDegree_mul_le
    rw [Fpoly_degree] at hm
    rw [natDegree_C]
    omega
  have he : ∀ s : ℝ, P.eval (cis s) = cis (((n+1:ℕ):ℝ)*s) * ↑(sin s * p x s) := by
    intro s
    have hs : (1-cis s^2)*Complex.I = 2 * cis s * ↑(sin s) := by
      rw [Complex.ofReal_sin,Complex.sin,cis,neg_mul,Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]
    simp only [P,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C,Fpoly_eval,
      F_cis hx (by omega),Nat.cast_add,Nat.cast_one,Complex.ofReal_mul]
    have e : cis (((n:ℝ)+1)*s) = cis (n*s)*cis s := by
      rw [add_mul,one_mul]; simp [cis,add_mul,Complex.exp_add]
    rw [e]
    linear_combination (cis (n*s) * (p x s:ℂ) / 2) * hs
  have hf : Continuous (fun t => sin t * p x t) := by unfold p nodal; fun_prop
  have h := first_lower (N:=n+1) (by omega) hf P hd he hr hr1 θ
  have norm : ∀ z : ℂ, ‖P.eval z‖ = ‖(1-z^2)*F x z‖ / 4 := by
    intro z
    simp only [P,eval_mul,eval_sub,eval_one,eval_pow,eval_X,eval_C,Fpoly_eval]
    rw [norm_mul,norm_div,Complex.norm_I]; norm_num; ring
  rw [norm] at h
  unfold smooth
  change _ ≤ 1 / (2 * π) * ∫ s in -π..π, poisson ρ (θ-s) * |sin s * p x s|
  have ma : 0 ≤ massA x := intervalIntegral.integral_nonneg (by linarith [pi_pos]) (fun _ _ => abs_nonneg _)
  have hpow := pow_le_pow_of_le_one hr.le hr1.le (show 2*n-2 ≤ 2*(n+1) by omega)
  have hbound : 6*ρ^(2*(n+1))/(1-ρ)*massA x ≤ 2*π*(6*massA x * ρ^(2*n-2)/(1-ρ)) := by
    have ho : 0 < 1-ρ := by linarith
    field_simp
    calc
      _ ≤ ρ^(2*n-2)*massA x := mul_le_mul_of_nonneg_right hpow ma
      _ ≤ 2*π*(ρ^(2*n-2)*massA x) := le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three])
      _ = _ := by ring
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  rw [sub_mul,show ∀ y : ℝ, y / π * (2*π) = 2*y by intro y; field_simp]
  unfold massA density at *
  linarith
#print axioms first_bound
end Leb
