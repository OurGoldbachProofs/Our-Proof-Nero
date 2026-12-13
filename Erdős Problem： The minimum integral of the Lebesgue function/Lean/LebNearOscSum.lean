import LebNearOscCell

open Real MeasureTheory Filter
open scoped Real Interval
noncomputable section
namespace Leb.Osc
variable {d L : ℝ} {f : ℝ → ℝ} {n : ℕ}

private theorem step_bound {h k : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (hh : 0 < h)
    (hk : 1 ≤ k) (hp : (k+1)*h ≤ π) :
    (wt d (k*h) * (L * ((k+1)*h-k*h)) +
      (wt d (k*h) - wt d ((k+1)*h)) * (L*(k*h))) * ((k+1)*h-k*h) +
      L*h * ((k+1)*h) * wt d ((k+1)*h) ≤
    L*h * (k*h) * wt d (k*h) + L*h*π*4*(log (k+1) - log k) := by
  have hk0 : 0 < k := by linarith
  have lt : k*h ≤ (k+1)*h := by linarith
  have dwn := wt_decreasing hd (mul_pos hk0 hh) lt hp
  have bound : h * wt d (k*h) ≤ π*(1/k) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hk0]
    convert wt_mul hd (mul_pos hk0 hh).le (lt.trans hp) using 1
    ring
  have main : h * wt d (k*h) + h * wt d ((k+1)*h) ≤ π * 4 * (log (k+1) - log k) := by
    linarith [mul_le_mul_of_nonneg_left dwn hh.le, mul_le_mul_of_nonneg_left (log_diff hk) pi_pos.le]
  linarith only [mul_le_mul_of_nonneg_left main (mul_nonneg hL hh.le)]

theorem half_bound (hd : 0 < d) (hL : 0 ≤ L) (zero : f 0 = 0)
    (lip : ∀ s t, |f s - f t| ≤ L * |s-t|) (hn : 0 < n) :
    |∫ t in (0:ℝ)..π, signal d n f t| ≤ L * (π/n) * π * (2 + 4 * log n) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  let h := π / n
  have hh : 0 < h := by unfold h; positivity
  have nh : (n:ℝ)*h = π := mul_div_cancel₀ π pn.ne'
  have hp (k : ℕ) (hk : k ≤ n) : (k:ℝ)*h ≤ π := by
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans_eq nh
  have recBound (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) :
      |∫ t in (0:ℝ)..((k:ℝ)*h), signal d n f t| + L*h * ((k:ℝ)*h) * wt d (k*h) ≤
        L*h*π * (2 + 4 * log k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one,one_mul,Real.log_one,mul_zero,add_zero]
      have hp1 : h ≤ π := by simpa using hp 1 kn
      have est : |∫ t in (0:ℝ)..h, signal d n f t| ≤ L*π*h := by
        rw [← Real.norm_eq_abs]
        have z := intervalIntegral.norm_integral_le_of_norm_le_const
          (a:=0) (b:=h) (f:=signal d n f) (C:=L*π) (by
            intro t ht
            rw [Set.uIoc_of_le hh.le] at ht
            rw [Real.norm_eq_abs]
            apply signal_bound hd hL zero lip n
            rw [abs_of_pos ht.1]
            exact ht.2.trans hp1)
        simpa [abs_of_pos hh] using z
      linarith only [est, mul_le_mul_of_nonneg_left (wt_mul hd hh.le hp1) (mul_nonneg hL hh.le)]
    | succ k hk ih =>
      have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
      have kl : 0 < k*h := mul_pos (by linarith) hh
      have kr : k*h ≤ ((k:ℝ)+1)*h := by linarith
      have pr : ((k:ℝ)+1)*h ≤ π := by simpa using hp (k+1) kn
      have total := signal_int hd hL zero lip n
      have first : IntervalIntegrable (signal d n f) volume 0 (k*h) := by
        apply total.mono_set
        rw [Set.uIcc_of_le kl.le,Set.uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
        exact Set.Icc_subset_Icc (by linarith [pi_pos]) (kr.trans pr)
      have second : IntervalIntegrable (signal d n f) volume (k*h) ((k+1:ℝ)*h) := by
        apply total.mono_set
        rw [Set.uIcc_of_le kr,Set.uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
        exact Set.Icc_subset_Icc (by linarith [pi_pos]) pr
      have eq : (n : ℝ)*((k:ℝ)*h + (k+1:ℝ)*h) = ↑(2*k+1)*π := by
        push_cast
        rw [← nh]
        ring
      have cell := cell_error hd hL zero lip n kl kr pr eq
      rw [Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals first second]
      apply (add_le_add_left (abs_add_le _ _) _).trans
      linarith only [ih (by omega), cell, step_bound hd hL hh hk' pr]
  have fin := recBound n hn le_rfl
  rw [nh] at fin
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (wt_nonneg _ _))).trans fin

#print axioms half_bound
end Leb.Osc

