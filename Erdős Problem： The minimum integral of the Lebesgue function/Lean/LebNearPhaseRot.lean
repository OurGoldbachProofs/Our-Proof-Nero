import LebBase
noncomputable section
namespace Leb
open Complex
variable {f : ℂ → ℂ}
def rot (f : ℂ → ℂ) (t s : ℝ) := f (cis (-(t/2)) * s) / f (cis (t/2) * s)
theorem norm_rot_arg (t s : ℝ) : ‖cis t * (s : ℂ)‖ = |s| := by
  simp [cis,Complex.norm_exp]
theorem rot_zero_t (nz : ∀ z, ‖z‖ < 1 → f z ≠ 0) (s : ℝ) (hs : |s| < 1) :
    rot f 0 s = 1 := by
  simp [rot, div_self (nz (s : ℂ) (by simpa using hs)), cis]
theorem rot_unit (nz : ∀ z, ‖z‖ < 1 → f z ≠ 0) (realF : ∀ z, f (star z) = star (f z))
    (t s : ℝ) (hs : |s| < 1) : ‖rot f t s‖ = 1 := by
  have e : cis (-(t/2)) * (s : ℂ) = star (cis (t/2) * (s : ℂ)) := by
    simp [cis,← Complex.exp_conj,map_ofNat]
  rw [rot, norm_div, e, realF, norm_star, div_self]
  exact norm_ne_zero_iff.mpr (nz _ (by rwa [norm_rot_arg]))

variable (hf : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ f z) (nz : ∀ z, ‖z‖ < 1 → f z ≠ 0)
include hf nz
private theorem quotient_der {a b : ℝ → ℂ} {u v : ℂ} {x : ℝ}
    (ha : HasDerivAt a u x) (hb : HasDerivAt b v x) (ah : ‖a x‖ < 1) (bh : ‖b x‖ < 1) :
    HasDerivAt (fun y => f (a y) / f (b y))
      (f (a x) / f (b x) * (u * logDeriv f (a x) - v * logDeriv f (b x))) x := by
  have h := ((hf _ ah).hasDerivAt.comp x ha).div ((hf _ bh).hasDerivAt.comp x hb) (nz _ bh)
  convert h using 1 <;> try rfl
  simp only [logDeriv,Pi.div_apply,Function.comp_apply]
  field_simp [nz _ ah,nz _ bh]

theorem rot_deriv (t s : ℝ) (hs : |s| < 1) :
    HasDerivAt (fun u => rot f u s)
      (rot f t s * (-I / 2) * s * (cis (-(t/2)) * logDeriv f (cis (-(t/2)) * s) +
      cis (t/2) * logDeriv f (cis (t/2) * s))) t := by
  have d := (hasDerivAt_id' t).div_const (2 : ℝ)
  have da := ((d.neg.ofReal_comp.mul_const I).cexp).mul_const (s : ℂ)
  have db := ((d.ofReal_comp.mul_const I).cexp).mul_const (s : ℂ)
  convert quotient_der hf nz da db (by exact (norm_rot_arg _ s).trans_lt hs)
    (by exact (norm_rot_arg _ s).trans_lt hs) using 1 <;> try rfl
  simp only [Pi.neg_apply,rot,cis,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem rot_radial (t s : ℝ) (hs : |s| < 1) :
    HasDerivAt (rot f t)
      (rot f t s * (cis (-(t/2)) * logDeriv f (cis (-(t/2)) * s) -
      cis (t/2) * logDeriv f (cis (t/2) * s))) s := by
  have d := (hasDerivAt_id' s).ofReal_comp
  convert quotient_der hf nz (d.const_mul (cis (-(t/2))))
    (d.const_mul (cis (t/2))) (by exact (norm_rot_arg _ s).trans_lt hs)
    (by exact (norm_rot_arg _ s).trans_lt hs) using 1 <;> try rfl
  simp [rot]
variable (hunit : ∀ t s, |s| < 1 → ‖rot f t s‖ = 1)
include hunit
omit hf nz hunit in
private theorem nrot (t : ℝ) : ‖cis t‖ = 1 := by simp [cis,Complex.norm_exp]

theorem rot_sub_one {B : ℝ} (hd : ∀ z, ‖z‖ ≤ 1/2 → ‖logDeriv f z‖ ≤ B)
    (t s : ℝ) (hs : |s| ≤ 1/2) : ‖rot f t s - 1‖ ≤ 2 * B * |s| := by
  have bound : ∀ y ∈ Set.Icc (-(1/2:ℝ)) (1/2), |y| ≤ 1/2 := fun y hy => abs_le.mpr hy
  have h := (convex_Icc (-(1/2:ℝ)) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (f := rot f t) (C := 2*B)
    (fun y hy => (rot_radial hf nz t y (by linarith [bound y hy])).differentiableAt)
    (by
      intro y hy
      have lt : |y| < 1 := by linarith [bound y hy]
      rw [(rot_radial hf nz t y lt).deriv,norm_mul,hunit _ _ lt,one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul,nrot,nrot,one_mul,one_mul,two_mul]
      exact add_le_add (hd _ ((norm_rot_arg _ y).trans_le (bound y hy)))
        (hd _ ((norm_rot_arg _ y).trans_le (bound y hy))))
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,by norm_num⟩) (abs_le.mp hs)
  have z : rot f t 0 = 1 := by simp [rot,div_self (nz 0 (by simp))]
  simpa [z] using h

theorem rot_large {B : ℝ} (t s : ℝ) (hs : |s| < 1)
    (hd : ∀ z, ‖z‖ = |s| → ‖logDeriv f z‖ ≤ B) :
    ‖deriv (fun u => rot f u s) t‖ ≤ B := by
  rw [(rot_deriv hf nz t s hs).deriv,norm_mul,norm_mul,norm_mul,hunit _ _ hs,
    one_mul,norm_div,norm_neg,norm_I,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
  rw [norm_mul,norm_mul,nrot,nrot,one_mul,one_mul]
  have hh := hd _ (norm_rot_arg (-(t/2)) s)
  have hn := hd _ (norm_rot_arg (t/2) s)
  have h0 := (norm_nonneg _).trans hh
  calc
    _ ≤ 1/2 * |s| * (B+B) := mul_le_mul_of_nonneg_left (add_le_add hh hn) (by positivity)
    _ ≤ B := by nlinarith

theorem rot_small {C : ℝ} (hd : ∀ z, ‖z‖ ≤ 1/2 → ‖logDeriv f z‖ ≤ C)
    (diff : ∀ z, ‖z‖ ≤ 1/2 → ‖logDeriv f z - logDeriv f (-z)‖ ≤ 16*C*‖z‖)
    (t s : ℝ) (hs : |s| ≤ 1/2) :
    ‖deriv (fun u => rot f u s) t + deriv (fun u => rot f u (-s)) t‖ ≤
      (4*C^2+16*C)*s^2 := by
  have neg : |-s| ≤ 1/2 := by rwa [abs_neg]
  have hc : 0 ≤ C := (norm_nonneg _).trans (hd 0 (by simp))
  have aux (a : ℝ) : ‖rot f t s * logDeriv f (cis a * s) -
      rot f t (-s) * logDeriv f (cis a * (-s:ℝ))‖ ≤ (4*C^2+16*C)*|s| := by
    have H := (norm_rot_arg a s).trans_le hs
    have H' := (norm_rot_arg a (-s)).trans_le neg
    have D := diff _ H
    rw [norm_rot_arg] at D
    have r1 := rot_sub_one hf nz hunit hd t s hs
    have r2 := rot_sub_one hf nz hunit hd t (-s) neg
    rw [abs_neg] at r2
    rw [Complex.ofReal_neg,mul_neg] at H' ⊢
    calc
      _ = ‖(rot f t s - 1) * logDeriv f (cis a * s) +
          (logDeriv f (cis a * s) - logDeriv f (-(cis a * s))) -
          (rot f t (-s) - 1) * logDeriv f (-(cis a * s))‖ := by congr 1; ring
      _ ≤ _ := by
        apply (norm_sub_le _ _).trans
        apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
        rw [norm_mul,norm_mul]
        apply (add_le_add (add_le_add (mul_le_mul r1 (hd _ H) (norm_nonneg _) (by positivity)) D)
          (mul_le_mul r2 (hd _ H') (norm_nonneg _) (by positivity))).trans
        exact le_of_eq (by ring)
  have v := aux (-(t/2))
  have w := aux (t/2)
  rw [(rot_deriv hf nz t s (by linarith)).deriv,
      (rot_deriv hf nz t (-s) (by linarith)).deriv]
  calc
    _ = ‖(-I/2) * s * (cis (-(t/2)) * (rot f t s * logDeriv f (cis (-(t/2)) * s) -
        rot f t (-s) * logDeriv f (cis (-(t/2)) * (-s:ℝ))) +
        cis (t/2) * (rot f t s * logDeriv f (cis (t/2) * s) -
        rot f t (-s) * logDeriv f (cis (t/2) * (-s:ℝ))))‖ := by congr 1; push_cast; ring
    _ ≤ _ := by
      rw [norm_mul,norm_mul,norm_div,norm_neg,norm_I,Complex.norm_ofNat,
        Complex.norm_real,Real.norm_eq_abs]
      apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
      rw [norm_mul,norm_mul,nrot,nrot,one_mul,one_mul]
      apply (mul_le_mul_of_nonneg_left (add_le_add v w) (by positivity : 0 ≤ 1/2 * |s|)).trans
      rw [← sq_abs s]
      exact le_of_eq (by ring)
#print axioms rot_small
end Leb
