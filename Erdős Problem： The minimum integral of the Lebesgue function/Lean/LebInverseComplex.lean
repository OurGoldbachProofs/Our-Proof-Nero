import LebInverseShift
import LebInverseComplexAlg
import LebInverseKernel
namespace Leb
noncomputable section
def zHd (h d : ℝ) (z w : ℂ) :=
  (zreg h z*zreg h w+(d:ℂ)^2)/(2*(zsin z+(d:ℂ)^2)*(zsin w+(d:ℂ)^2))
def zH (h δ : ℝ) (z w : ℂ) :=
  (4*zHd h δ ((z-w)/2) ((z+w)/2) - zHd h (2*δ) ((z-w)/2) ((z+w)/2))/3

theorem zH_real (h δ θ φ : ℝ) :
    zH h δ θ φ = ↑(H h δ (a (θ-φ)) (a (θ+φ))) := by
  unfold zH zHd H Hd smoothFactor a w
  push_cast
  rw [← Complex.ofReal_sub,← Complex.ofReal_add]
  rw [show ((θ-φ : ℝ):ℂ)/2 = ↑((θ-φ)/2) by push_cast; rfl,
      show ((θ+φ : ℝ):ℂ)/2 = ↑((θ+φ)/2) by push_cast; rfl]
  rw [zreg_real,zreg_real]
  simp only [zsin, ← Complex.ofReal_sin, ← Complex.ofReal_pow, sq_abs]
  push_cast
  ring

theorem zH_symm (h δ : ℝ) (z w : ℂ) : zH h δ z w = zH h δ w z := by
  unfold zH zHd zreg zsin
  rw [show (w-z)/2 = -((z-w)/2) by ring, Complex.sin_neg, neg_sq, add_comm w z]

theorem zH_periodic_left (h δ : ℝ) (w : ℂ) :
    Function.Periodic (fun z => zH h δ z w) (2 * ↑Real.pi) := by
  intro z
  dsimp only [zH,zHd,zreg,zsin]
  rw [show (z+2*↑Real.pi-w)/2 = (z-w)/2 + ↑Real.pi by ring,
    show (z+2*↑Real.pi+w)/2 = (z+w)/2 + ↑Real.pi by ring]
  simp only [Complex.sin_add_pi,neg_sq]

theorem zH_periodic_right (h δ : ℝ) (z : ℂ) :
    Function.Periodic (zH h δ z) (2 * ↑Real.pi) := by
  intro w
  rw [zH_symm h δ z _, zH_symm h δ z w]
  exact zH_periodic_left h δ z w

variable {h δ : ℝ} {z w : ℂ}
private theorem zsmall (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1) :
    h ≤ 1/10 ∧ 10*h/δ^2 ≤ 1/2 := by
  constructor
  · nlinarith
  · rw [div_le_iff₀ (by positivity : 0 < δ^2)]
    linarith

private theorem zden (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |z.im| ≤ h) {d : ℝ} (hd' : δ ≤ d) :
    ‖(zsin z+(d:ℂ)^2) - ↑(|Real.sin z.re|^2+d^2)‖ ≤ (10*h/δ^2)*(|Real.sin z.re|^2+d^2) := by
  rw [Complex.ofReal_add,Complex.ofReal_pow d,add_sub_add_right_eq_sub]
  refine (zsin_bound hh (zsmall hh hδ hd hu).1 hz).trans ?_
  calc
    _ = (10*h/δ^2)*δ^2 := (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg |Real.sin z.re|]) (by positivity)

private theorem znum (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |z.im| ≤ h) (hw : |w.im| ≤ h) {d : ℝ} (hd' : δ ≤ d) :
    ‖(zreg h z*zreg h w+(d:ℂ)^2) - ↑(|Real.sin z.re| * |Real.sin w.re|+d^2)‖ ≤
      100*(10*h/δ^2)*(|Real.sin z.re| * |Real.sin w.re|+d^2) := by
  have za := zreg_bound hh (zsmall hh hδ hd hu).1 hz
  have wa := zreg_bound hh (zsmall hh hδ hd hu).1 hw
  have wh := norm_sub_norm_le (zreg h w) (↑|Real.sin w.re|)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_abs] at wh
  have bound : ‖zreg h w‖ ≤ 2 := by nlinarith [Real.abs_sin_le_one w.re]
  rw [Complex.ofReal_add,Complex.ofReal_pow d,add_sub_add_right_eq_sub,Complex.ofReal_mul]
  rw [show zreg h z*zreg h w - ↑|Real.sin z.re| * ↑|Real.sin w.re| =
    (zreg h z - ↑|Real.sin z.re|)*zreg h w +
     ↑|Real.sin z.re| * (zreg h w- ↑|Real.sin w.re|) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  refine (add_le_add (mul_le_mul za bound (norm_nonneg _) (by positivity))
    (mul_le_mul (Real.abs_sin_le_one z.re) wa (norm_nonneg _) (by norm_num))).trans ?_
  calc
    _ ≤ 100*(10*h) := by linarith
    _ = 100*(10*h/δ^2)*δ^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (abs_nonneg (Real.sin z.re)) (abs_nonneg (Real.sin w.re))]) (by positivity)

theorem zHd_bound (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |z.im| ≤ h) (hw : |w.im| ≤ h) {d : ℝ} (hd' : δ ≤ d) :
    ‖zHd h d z w - ↑(Kd d |Real.sin z.re| |Real.sin w.re|)‖ ≤
    412*(10*h/δ^2)*Kd d |Real.sin z.re| |Real.sin w.re| := by
  have dp : 0 < d := hd.trans_le hd'
  exact zdiv_err (by positivity) (by positivity) (by positivity) (by positivity)
    (zsmall hh hδ hd hu).2 (znum hh hδ hd hu hz hw hd') (zden hh hδ hd hu hz hd') (zden hh hδ hd hu hw hd')

theorem zargs (hz : |z.im| ≤ h) (hw : |w.im| ≤ h) :
    |((z-w)/2).im| ≤ h ∧ |((z+w)/2).im| ≤ h := by
  simp [abs_le] at hz hw ⊢
  constructor <;> constructor <;> linarith

theorem zH_bound (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |z.im| ≤ h) (hw : |w.im| ≤ h) :
    ‖zH h δ z w - ↑(K δ z.re w.re)‖ ≤ 10^8*h/δ^2*K δ z.re w.re := by
  obtain ⟨hz',hw'⟩ := zargs hz hw
  have lo := zHd_bound hh hδ hd hu hz' hw' (le_refl δ)
  have hi := zHd_bound hh hδ hd hu hz' hw' (show δ ≤ 2*δ by linarith)
  have e : ((z-w)/2).re = (z.re-w.re)/2 := by simp
  have f : ((z+w)/2).re = (z.re+w.re)/2 := by simp
  rw [e,f] at lo hi
  let x := a (z.re-w.re)
  let y := a (z.re+w.re)
  have ax : 0 ≤ x := abs_nonneg _
  have ay : 0 ≤ y := abs_nonneg _
  have m := Kd_double_le hd ax ay
  have p := Kd_pos hd ax ay
  have k := Kd_le_K hd ax ay
  change ‖zH h δ z w - ↑(Kraw δ x y)‖ ≤ 10^8*h/δ^2*Kraw δ x y
  unfold zH
  generalize zHd h δ ((z-w)/2) ((z+w)/2) = A at lo ⊢
  generalize zHd h (2*δ) ((z-w)/2) ((z+w)/2) = B at hi ⊢
  rw [show (4*A-B)/3 - ↑(Kraw δ x y) =
      (4*(A-↑(Kd δ x y))-(B-↑(Kd (2*δ) x y)))/3 by unfold Kraw; push_cast; ring]
  rw [norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : 0 < (3:ℝ))).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  refine (add_le_add (mul_le_mul_of_nonneg_left lo (by norm_num : 0 ≤ (4:ℝ))) hi).trans ?_
  change 4*(412*(10*h/δ^2)*Kd δ x y)+412*(10*h/δ^2)*Kd (2*δ) x y ≤ _
  have q := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 412*(10*h/δ^2))
  have q2 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 10^8*h/δ^2)
  have q3 := mul_nonneg (show 0 ≤ h/δ^2 by positivity) p.le
  simp only [div_eq_mul_inv] at q q2 q3 ⊢
  linarith only [q,q2,q3]
#print axioms zH_bound

private theorem zHd_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {p : E} (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p)
    (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |(f p).im| ≤ h) (hw : |(g p).im| ≤ h) {d : ℝ} (hd' : δ ≤ d) :
    DifferentiableAt ℂ (fun x => zHd h d (f x) (g x)) p := by
  obtain ⟨hs,he⟩ := zsmall hh hδ hd hu
  have ne : ∀ u : ℂ, |u.im| ≤ h → zsin u + (d:ℂ)^2 ≠ 0 := by
    intro u him
    have dp := hd.trans_le hd'
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
      (zlower (by positivity) he (zden hh hδ hd hu him hd')))
  have den : DifferentiableAt ℂ (fun x => 2*(zsin (f x)+(d:ℂ)^2)*(zsin (g x)+(d:ℂ)^2)) p :=
    ((((zsin_diff _).comp p hf).add_const ((d:ℂ)^2)).const_mul 2).mul (((zsin_diff _).comp p hg).add_const ((d:ℂ)^2))
  have num := (((((zreg_diff hh hs hz).comp p hf).mul ((zreg_diff hh hs hw).comp p hg)).add_const
    ((d:ℂ)^2)))
  have hne : 2*(zsin (f p)+(d:ℂ)^2)*(zsin (g p)+(d:ℂ)^2) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (ne _ hz)) (ne _ hw)
  have dinv := (hasDerivAt_inv hne).differentiableAt.comp p den
  unfold zHd
  simp only [div_eq_mul_inv]
  exact num.mul dinv

private theorem zH_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {p : E} (hf : DifferentiableAt ℂ f p) (hg : DifferentiableAt ℂ g p)
    (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |(f p).im| ≤ h) (hw : |(g p).im| ≤ h) :
    DifferentiableAt ℂ (fun x => zH h δ (f x) (g x)) p := by
  obtain ⟨a,b⟩ := zargs hz hw
  have l : DifferentiableAt ℂ (fun x => (f x-g x)/2) p := by
    simp only [div_eq_mul_inv]; exact (hf.sub hg).mul_const _
  have r : DifferentiableAt ℂ (fun x => (f x+g x)/2) p := by
    simp only [div_eq_mul_inv]; exact (hf.add hg).mul_const _
  have diff (d : ℝ) (hd' : δ ≤ d) : DifferentiableAt ℂ (fun x => zHd h d ((f x-g x)/2) ((f x+g x)/2)) p := zHd_diff (E := E) (f := fun x => (f x-g x)/2) (g := fun x => (f x+g x)/2) (p := p) l r
    hh hδ hd hu a b (d := d) hd'
  unfold zH
  simp only [div_eq_mul_inv] at diff ⊢
  exact (((diff δ le_rfl).const_mul 4).sub (diff (2*δ) (by linarith))).mul_const _

theorem zH_diff_left (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |z.im| ≤ h) (hw : |w.im| ≤ h) :
    DifferentiableAt ℂ (fun x => zH h δ x w) z :=
  zH_diff differentiableAt_id (differentiableAt_const _) hh hδ hd hu hz hw

theorem zH_diff_right (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : |z.im| ≤ h) (hw : |w.im| ≤ h) :
    DifferentiableAt ℂ (zH h δ z) w :=
  zH_diff (differentiableAt_const _) differentiableAt_id hh hδ hd hu hz hw

theorem zH_continuous (hh : 0 < h) (hδ : 1000*h ≤ δ^2) (hd : 0 < δ) (hu : δ ≤ 1) :
    ContinuousOn (fun p : ℂ × ℂ => zH h δ p.1 p.2) {p | |p.1.im| ≤ h ∧ |p.2.im| ≤ h} := by
  intro p hp
  exact (zH_diff differentiableAt_fst differentiableAt_snd hh hδ hd hu hp.1 hp.2).continuousAt.continuousWithinAt
#print axioms zH_continuous
end
end Leb
