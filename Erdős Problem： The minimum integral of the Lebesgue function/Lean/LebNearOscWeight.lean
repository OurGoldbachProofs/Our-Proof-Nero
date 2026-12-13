import LebBase

open Real MeasureTheory Filter
open scoped Real Interval
noncomputable section
namespace Leb
namespace Osc

def wave (n : ℕ) (t : ℝ) := Real.sign (sin (n*t)) * cos (n*t)

def wt (d t : ℝ) := g d (a t) / a t

theorem wt_nonneg (d t : ℝ) : 0 ≤ wt d t := by
  unfold wt g a w
  positivity

theorem wt_even (d t : ℝ) : wt d (-t) = wt d t := by
  simp [wt,a,w,neg_div]

theorem wt_mul {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hp : t ≤ π) :
    wt d t * t ≤ π := by
  have ha : 0 ≤ a t := abs_nonneg _
  have hat : t ≤ π * a t := by
    have h := (Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)).trans
      (le_abs_self (sin (t / 2)))
    have ht' : t / π ≤ a t := by
      unfold a w
      convert h using 1
      ring
    exact (div_le_iff₀ Real.pi_pos).mp ht' |>.trans_eq (mul_comm _ _)
  have hg : g d (a t) ≤ 1 := by
    unfold g
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((a t)^2), sq_nonneg (a t * d)]
  calc
    _ ≤ wt d t * (π * a t) := mul_le_mul_of_nonneg_left hat (wt_nonneg d t)
    _ ≤ π := by
      rcases ha.eq_or_lt with h | h
      · rw [← h,mul_zero,mul_zero]
        exact Real.pi_pos.le
      · unfold wt
        rw [← mul_assoc, mul_right_comm,div_mul_cancel₀ _ h.ne']
        exact mul_le_of_le_one_left Real.pi_pos.le hg

theorem wt_decreasing {d s t : ℝ} (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ π) :
    wt d t ≤ wt d s := by
  have hsa : 0 < a s := abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have has : a s ≤ a t := by
    unfold a w
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))]
    exact Real.monotoneOn_sin ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have hgs : g d (a t) ≤ g d (a s) := by
    unfold g
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  exact div_le_div₀ (by unfold g; positivity) hgs hsa has

theorem wave_zero {n : ℕ} {l r : ℝ} {k : ℕ} (hk : (n : ℝ) * (l+r) = ↑(2*k+1) * π) :
    (∫ t in l..r, wave n t) = 0 := by
  have rev : (fun t : ℝ => wave n (l+r-t)) = fun t : ℝ => -wave n t := by
    funext t
    unfold wave
    rw [mul_sub,hk,Real.sin_nat_mul_pi_sub,Real.cos_nat_mul_pi_sub]
    simp [pow_add,pow_mul]
  have eq := intervalIntegral.integral_comp_sub_left (a:=l) (b:=r) (wave n) (l+r)
  rw [rev, intervalIntegral.integral_neg,add_sub_cancel_right,add_sub_cancel_left] at eq
  linarith

theorem wave_bound (n : ℕ) (t : ℝ) : |wave n t| ≤ 1 := by
  unfold wave
  rw [abs_mul]
  have h : |Real.sign (sin (n*t))| ≤ 1 := by
    unfold Real.sign
    split_ifs <;> simp
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (Real.abs_cos_le_one _)

theorem wave_meas (n : ℕ) : Measurable (wave n) := by
  unfold wave Real.sign
  apply Measurable.mul
  · apply Measurable.ite (by measurability) (by fun_prop)
    apply Measurable.ite (by measurability) (by fun_prop) (by fun_prop)
  · fun_prop

theorem wave_int (n : ℕ) (l r : ℝ) : IntervalIntegrable (wave n) volume l r := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (wave_meas n).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (wave_bound n t)

def signal (d : ℝ) (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := wt d t * (wave n t * f t)

variable {d L : ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem amp_bound (zero : f 0 = 0) (lip : ∀ s t, |f s - f t| ≤ L * |s-t|) (t : ℝ) :
    |f t| ≤ L * |t| := by
  simpa [zero] using lip t 0

theorem signal_bound (hd : 0 < d) (hL : 0 ≤ L) (zero : f 0 = 0)
    (lip : ∀ s t, |f s - f t| ≤ L * |s-t|) (n : ℕ)
    {t : ℝ} (ht : |t| ≤ π) : |signal d n f t| ≤ L * π := by
  have he : wt d |t| = wt d t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,wt_even]
  unfold signal
  rw [abs_mul,abs_of_nonneg (wt_nonneg _ _),abs_mul]
  calc
    _ ≤ wt d t * (1 * (L * |t|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (wave_bound n t) (amp_bound zero lip t)
        (abs_nonneg _) zero_le_one) (wt_nonneg _ _)
    _ = L * (wt d |t| * |t|) := by rw [he]; ring
    _ ≤ L * π := mul_le_mul_of_nonneg_left (wt_mul hd (abs_nonneg _) ht) hL

theorem signal_int (hd : 0 < d) (hL : 0 ≤ L) (zero : f 0 = 0)
    (lip : ∀ s t, |f s - f t| ≤ L * |s-t|) (n : ℕ) :
    IntervalIntegrable (signal d n f) volume (-π) π := by
  have cont : Continuous f := by
    apply LipschitzWith.continuous (K := ⟨L,hL⟩)
    exact LipschitzWith.of_dist_le_mul (fun s t => by rw [Real.dist_eq,Real.dist_eq]; exact lip s t)
  have hw : Measurable (wt d) := by unfold wt g a w; fun_prop
  have meas : Measurable (signal d n f) := hw.mul ((wave_meas n).mul cont.measurable)
  refine (intervalIntegrable_const (c := L*π)).mono_fun' meas.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (Real.norm_eq_abs _).trans_le (signal_bound hd hL zero lip n (abs_le.mpr ⟨ht.1.le,ht.2⟩))

end Osc
end Leb
