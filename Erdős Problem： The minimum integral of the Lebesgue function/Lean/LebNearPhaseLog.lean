import Mathlib
open Metric Complex Set
namespace Leb

theorem symmetric_sub_bound {D : ℂ → ℂ} {C : ℝ}
    (hd : DifferentiableOn ℂ D (ball 0 (3/4)))
    (hb : ∀ w ∈ ball (0:ℂ) (3/4), ‖D w‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖D z - D (-z)‖ ≤ 16 * C * ‖z‖ := by
  have h0 := hb 0 (mem_ball_self (by norm_num))
  have hc := (norm_nonneg _).trans h0
  have h : MapsTo D (ball 0 (3/4)) (closedBall (D 0) (2*C)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [hb w hw])
  have p (w : ℂ) (hw : ‖w‖ ≤ 1/2) : dist (D w) (D 0) ≤ 2*C / (3/4) * ‖w‖ := by
    simpa using Complex.dist_le_div_mul_dist_of_mapsTo_ball hd h
      (show w ∈ ball (0 : ℂ) (3/4) from mem_ball_zero_iff.mpr (by linarith))
  have a := p (-z) (by simpa using hz)
  rw [norm_neg,dist_comm] at a
  rw [← dist_eq_norm_sub]
  linarith [dist_triangle (D z) (D 0) (D (-z)), p z hz, mul_nonneg hc (norm_nonneg z)]

theorem logDeriv_bound {F : ℂ → ℂ} {z : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ F (ball z r)) (hn : ∀ w ∈ ball z r, F w ≠ 0)
    (hb : ∀ w ∈ ball z r, |Real.log ‖F w‖| ≤ B) :
    ‖deriv F z / F z‖ ≤ 4 * B / r := by
  have hz := mem_ball_self (x := z) hr
  obtain ⟨L,Lz,dL⟩ := (((hf.deriv isOpen_ball).div hf hn).isExactOn_ball).with_val_at z 0
  have da (w : ℂ) (hw : w ∈ ball z r) :
      HasDerivAt (fun x => F x * exp (-L x)) 0 w := by
    convert ((hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul
      (dL w hw).neg.cexp) using 1
    have := hn w hw
    simp only [Pi.div_apply]
    field_simp
    <;> ring
  have bound (w : ℂ) (hw : w ∈ ball z r) : (L w).re ≤ 2 * B := by
    have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (f := fun x => F x * exp (-L x)) (fun x hx => (da x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (da x hx).deriv) hw hz
    simp only [Lz, neg_zero, exp_zero, mul_one] at eq
    have e := congrArg (fun c : ℂ => Real.log ‖c‖) eq
    simp only [norm_mul, norm_exp, neg_re, Real.log_mul (norm_ne_zero_iff.mpr (hn w hw))
      (Real.exp_pos _).ne', Real.log_exp] at e
    linarith [(abs_le.mp (hb w hw)).2,(abs_le.mp (hb z hz)).1]
  rw [le_div_iff₀ hr]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have ha0 : 0 < a := lt_of_le_of_lt (by linarith [(abs_nonneg _).trans (hb z hz)]) ha
  have den (w : ℂ) (hw : w ∈ ball z r) : (a : ℂ) - L w ≠ 0 := by
    intro e
    have k := congrArg Complex.re (sub_eq_zero.mp e)
    rw [ofReal_re] at k
    linarith [bound w hw]
  let g := fun w => L w / ((a : ℂ) - L w)
  have dg (w : ℂ) (hw : w ∈ ball z r) :=
    (dL w hw).div ((dL w hw).const_sub (a : ℂ)) (den w hw)
  have maps : MapsTo g (ball z r) (closedBall (g z) 1) := by
    intro w hw
    simp only [g, Lz,zero_div,mem_closedBall,dist_zero_right,norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr (den w hw)),one_mul]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    nlinarith [mul_nonneg ha0.le (show 0 ≤ a - 2 * (L w).re by linarith [bound w hw])]
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball
    (f := g) (fun w hw => (dg w hw).differentiableAt.differentiableWithinAt) maps hr
  have he : deriv g z = (deriv F z / F z) / a := by
    refine (dg z hz).deriv.trans ?_
    simp only [Pi.div_apply,Lz,sub_zero, zero_mul]
    have aa : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    field_simp
    <;> ring
  rw [he,norm_div _ (a : ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha0] at h
  simpa using (div_le_div_iff₀ ha0 hr).mp h
#print axioms logDeriv_bound
#print axioms symmetric_sub_bound
end Leb
