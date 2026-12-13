import Mathlib
open Real MeasureTheory
noncomputable section
namespace Leb

def eulerKernel (m : ℕ) (t : ℝ) := (1 - Real.cos (m*t)) * (Real.cos (t/2) / Real.sin (t/2) / 2)

private theorem step_kernel (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) π) :
    eulerKernel (m+1) t = eulerKernel m t +
      (Real.sin ((m : ℝ)*t) + Real.sin (((m+1 : ℕ) : ℝ)*t))/2 := by
  rcases ht.1.eq_or_lt with e|h
  · subst t; simp [eulerKernel]
  have hs := (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t / 2) (by linarith [ht.2])).ne'
  unfold eulerKernel
  rw [← sub_eq_iff_eq_add', ← sub_mul, sub_sub_sub_cancel_left, Real.cos_sub_cos, Real.sin_add_sin]
  rw [show (m * t - ((m+1 : ℕ) : ℝ)*t)/2 = -(t/2) by push_cast; ring,
    Real.sin_neg, Real.cos_neg]
  field_simp

theorem eulerKernel_continuous (m : ℕ) : ContinuousOn (eulerKernel m) (Set.Icc (0 : ℝ) π) := by
  induction m with
  | zero => simpa [eulerKernel,show eulerKernel 0 = fun _ => 0 by ext; simp [eulerKernel]] using (continuousOn_const (s := Set.Icc (0 : ℝ) π) (c := (0 : ℝ)))
  | succ m ih =>
    have hc : Continuous (fun t : ℝ => (Real.sin ((m : ℝ)*t) + Real.sin (((m+1 : ℕ) : ℝ)*t))/2) := by fun_prop
    exact (ih.add hc.continuousOn).congr (fun t ht => step_kernel m ht)

private theorem wave (m : ℕ) :
    (∫ t in (0 : ℝ)..π, Real.sin ((m : ℝ)*t)) = (m : ℝ)⁻¹ * (1 - (-1 : ℝ)^m) := by
  by_cases h : m = 0
  · simp [h]
  rw [intervalIntegral.integral_comp_mul_left Real.sin (Nat.cast_ne_zero.mpr h)]
  simp [Real.cos_nat_mul_pi]

private theorem step_integral (m : ℕ) :
    (∫ t in (0 : ℝ)..π, eulerKernel (m+1) t) = (∫ t in (0 : ℝ)..π, eulerKernel m t) +
      ((m : ℝ)⁻¹ * (1 - (-1 : ℝ)^m) +
       ((m+1 : ℕ) : ℝ)⁻¹ * (1 - (-1 : ℝ)^(m+1)))/2 := by
  have hs (k : ℕ) : Continuous (fun t : ℝ => Real.sin ((k : ℝ)*t)) := by fun_prop
  have hc : Continuous (fun t : ℝ => (Real.sin ((m : ℝ)*t) + Real.sin (((m+1 : ℕ) : ℝ)*t))/2) := by fun_prop
  rw [← wave, ← wave, ← intervalIntegral.integral_add ((hs m).intervalIntegrable _ _)
    ((hs (m+1)).intervalIntegrable _ _), ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add ((eulerKernel_continuous m).intervalIntegrable_of_Icc Real.pi_pos.le)
      (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le Real.pi_pos.le]
  exact fun t ht => step_kernel m ht

theorem euler_harmonic (n : ℕ) :
    (∫ t in (0 : ℝ)..π, (1-Real.cos ((2*n : ℝ)*t)) * (Real.cos (t/2) / Real.sin (t/2) / 2)) =
    2 * (harmonic (2*n) : ℝ) - harmonic n := by
  suffices (∫ t in (0 : ℝ)..π, eulerKernel (2*n) t) =
      2 * (harmonic (2*n) : ℝ) - harmonic n by simpa [eulerKernel] using this
  induction n with
  | zero => simp [eulerKernel]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, step_integral, step_integral, ih,
      harmonic_succ (2*n+1), harmonic_succ (2*n), harmonic_succ n,
      pow_succ _ (2*n+1), pow_succ _ (2*n), pow_mul]
    push_cast
    rw [show (2 : ℝ)*n+1+1 = 2*(n+1) by ring, mul_inv_rev]
    norm_num
    ring
#print axioms euler_harmonic
end Leb
