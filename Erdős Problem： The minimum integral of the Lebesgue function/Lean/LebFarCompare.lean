import LebFarPoint
import LebFarForm
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb.Far
variable {L : ℝ → ℝ → ℝ} {f g u v e : ℝ → ℝ}
set_option maxHeartbeats 1500000 in
theorem bil_upper (hL : Continuous (Function.uncurry L)) (sym : ∀ t s, L t s = L s t)
    (hn : ∀ t s, 0 ≤ L t s)
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) (hv : Continuous v)
    (he : Continuous e) (hp : ∀ t, 0 ≤ e t)
    (lf : ∀ t, 0 ≤ f t) (lg : ∀ t, 0 ≤ g t)
    (leu : ∀ t, u t ≤ w t) (lev : ∀ t, v t ≤ w t)
    {U : ℝ} (pos : 0 ≤ U)
    (fu : ∀ t, f t ≤ u t + U * e t) (gv : ∀ t, g t ≤ v t + U * e t) :
    bil L f g ≤ bil L u v + 2*U*bil L e w + U^2*bil L e e := by
  have ce : Continuous (fun t => U * e t) := continuous_const.mul he
  have cw : Continuous w := by unfold w; fun_prop
  have cmp : ∀ a : ℝ → ℝ, Continuous a → (∀ t, a t ≤ w t) → bil L e a ≤ bil L e w := by
    intro a ca ha
    exact bil_mono2 hL he ca he cw hn (fun t s => add_le_add
      (mul_le_mul_of_nonneg_left (ha s) (hp t))
      (mul_le_mul_of_nonneg_left (ha t) (hp s))) sym
  have main := bil_mono2 hL hf hg (hu.add ce) (hv.add ce) hn
    (fun t s => add_le_add (mul_le_mul (fu t) (gv s) (lg s) ((lf t).trans (fu t)))
      (mul_le_mul (fu s) (gv t) (lg t) ((lf s).trans (fu s)))) sym
  refine main.trans ?_
  have plus : ∀ a b : ℝ → ℝ, Continuous a → Continuous b →
      bil L (a + fun t => U * e t) b = bil L a b + U * bil L e b := by
    intro a b ca cb
    exact (bil_add_left hL ca ce cb).trans (congrArg (bil L a b + ·) (bil_smul_left hL he cb U))
  have second : ∀ a : ℝ → ℝ, Continuous a →
      bil L a (v + fun t => U * e t) = bil L a v + U * bil L e a := by
    intro a ca
    exact (bil_swap hL sym ca (hv.add ce)).trans ((plus v a hv ca).trans
      (congrArg (· + U * bil L e a) (bil_swap hL sym hv ca)))
  rw [plus u _ hu (hv.add ce),second u hu,second e he]
  linarith only [mul_le_mul_of_nonneg_left (cmp u hu leu) pos,
    mul_le_mul_of_nonneg_left (cmp v hv lev) pos]

theorem bil_comparison {n : ℕ} (hn : 1 ≤ (n : ℝ)) {D : ℝ} (hd : 0 ≤ D)
    (hL : Continuous (Function.uncurry L)) (sym : ∀ t s, L t s = L s t)
    (hl : ∀ t s, 0 ≤ L t s)
    {x : Fin n → ℝ} (ca : Continuous (smoothA x)) (cb : Continuous (smoothB x))
    (cz : Continuous (smoothA (zeros n))) (cy : Continuous (smoothB (zeros n)))
    (pa : ∀ t, 0 ≤ smoothA x t) (pb : ∀ t, 0 ≤ smoothB x t)
    (pz : ∀ t, 0 ≤ smoothA (zeros n) t) (py : ∀ t, 0 ≤ smoothB (zeros n) t)
    (ce : Continuous (discrepancy n))
    (lo : ∀ t, Real.sqrt 2 / π * r n * w t - D / (n:ℝ)^8 ≤
      Real.sqrt (smoothA x t * smoothB x t)) :
    bil L (smoothA (zeros n)) (smoothB (zeros n)) ≤ bil L (smoothA x) (smoothB x) +
      2*(2+4*D)*bil L (discrepancy n) w + (2+4*D)^2*bil L (discrepancy n) (discrepancy n) := by
  have cp := clip_cont n (4*D)
  have bd := clip_bounds hn (show 0 ≤ 4*D by positivity)
  have cu : Continuous (fun t => 2/π*clipped n (4*D) t) := continuous_const.mul cp
  have cv : Continuous (fun t => 1/π*clipped n (4*D) t) := continuous_const.mul cp
  have aux : ∀ t, Real.sqrt 2 / π * clipped n (4*D) t ≤
      Real.sqrt (smoothA x t * smoothB x t) := by
    intro t
    unfold clipped
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ Real.sqrt 2 / π),mul_zero]
    refine max_le (Real.sqrt_nonneg _) (le_trans ?_ (lo t))
    have hd' : 1 ≤ Real.sqrt 2 / π * 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four,show (1:ℝ) ≤ Real.sqrt 2 by norm_num]
    have e := mul_le_mul_of_nonneg_right hd' (show 0 ≤ D / (n:ℝ)^8 by positivity)
    calc
      _ = Real.sqrt 2 / π * r n * w t - Real.sqrt 2 / π * 4 * (D / (n:ℝ)^8) := by ring
      _ ≤ _ := sub_le_sub_left (by simpa only [one_mul] using e) _
  have lower := bil_mono2 hL cu cv ca cb hl (fun t s =>
    cross_amgm (pa t) (pb t) (pa s) (pb s) (bd t).1 (bd s).1 (aux t) (aux s)) sym
  have hh : 0 ≤ h n := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn)) (by positivity)
  have ph : ∀ t, 0 ≤ discrepancy n t := by intro t; unfold discrepancy; positivity
  have le : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → ∀ t, c * clipped n (4*D) t ≤ w t :=
    fun _ _ h t => (mul_le_of_le_one_left (bd t).1 h).trans (bd t).2.1
  have h₂ : 2/π ≤ 1 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have h₁ : 1/π ≤ 1 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  refine le_trans (bil_upper hL sym hl cz cy cu cv ce ph pz py (le _ (by positivity) h₂)
    (le _ (by positivity) h₁) (show 0 ≤ 2+4*D by positivity) ?_ ?_) (by linarith only [lower])
  · intro t
    have dd : smoothA (zeros n) t - 2/π*w t ≤ discrepancy n t := by
      unfold discrepancy
      linarith [le_abs_self (smoothA (zeros n) t - 2/π*w t),
        abs_nonneg (smoothB (zeros n) t - 1/π*w t),show 0 ≤ 1/(n:ℝ)^8 by positivity]
    nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr (bd t).2.1) h₂,(bd t).2.2]
  · intro t
    have dd : smoothB (zeros n) t - 1/π*w t ≤ discrepancy n t := by
      unfold discrepancy
      linarith [le_abs_self (smoothB (zeros n) t - 1/π*w t),
        abs_nonneg (smoothA (zeros n) t - 2/π*w t),show 0 ≤ 1/(n:ℝ)^8 by positivity]
    nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr (bd t).2.1) h₁,(bd t).2.2]
#print axioms bil_comparison
end Leb.Far
