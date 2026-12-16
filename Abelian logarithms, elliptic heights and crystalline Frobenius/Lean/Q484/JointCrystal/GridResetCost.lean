import Q484.JointCrystal.StoppedOrbit
import Q484.JointCrystal.MarkCost
import Q484.JointCrystal.GridBounds
import Q484.JointCrystal.BoundsAsymptotic

namespace Q484.JointCrystal
open Q484.Crystal Real Filter

variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

private theorem fixedExp (C : ℝ) : ∀ᶠ m : ℕ in atTop, C ≤ exp (m:ℝ) := by
  simpa using frame_poly_le_exp C 0

private theorem gridPolyExp (C : ℝ) (d D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ N ≤ m^D, C * (1 + (N:ℝ))^d ≤ exp (m:ℝ) := by
  filter_upwards [frame_poly_le_exp (|C| * 2^d) (D*d)] with m hm
  intro N hN
  have hn : (N:ℝ) ≤ (1 + (m:ℝ))^D :=
    (show (N:ℝ) ≤ (m:ℝ)^D by exact_mod_cast hN).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) D)
  have h : 1 + (N:ℝ) ≤ 2 * (1 + (m:ℝ))^D := by
    linarith [one_le_pow₀ (by simp : (1:ℝ) ≤ 1 + (m:ℝ)) (n := D)]
  apply le_trans _ hm
  rw [pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h d)
    (by positivity) (abs_nonneg _)

private theorem gridLogBound {N : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Node ι κ N) (l : ι) (t : Fin 2) :
    ‖rawFrame U (fiveShears (shearAt a)) (markAt a) (.log l t)‖ ≤
      (4 * ‖fun i j => U i j‖) * (1 + (N:ℝ))^6 := by
  let B := fiveShears (shearAt a)
  have hb (i j : Fin 2) : ‖B i j‖ ≤ (1 + (N:ℝ))^5 :=
    (gridShearBounds (fun z => a (.inr z)) i j).1
  have hu (i j : Fin 2) : ‖U i j‖ ≤ ‖fun i j => U i j‖ :=
    (norm_le_pi_norm (U i) j).trans (norm_le_pi_norm (fun i j => U i j) i)
  have hm (j : Fin 2) : ‖markAt a (.inl (l,j))‖ ≤ 1 + (N:ℝ) := by
    rw [markAt, Complex.norm_natCast]
    exact (show ((a (.inl (.inl (l,j)))).val : ℝ) ≤ (N:ℝ) by
      exact_mod_cast (a (.inl (.inl (l,j)))).isLt.le).trans (le_add_of_nonneg_left zero_le_one)
  have hmul (j : Fin 2) : ‖(U * B) t j‖ ≤ 2 * (‖fun i j => U i j‖ * (1 + (N:ℝ))^5) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have term (u : Fin 2) : ‖U t u * B u j‖ ≤ ‖fun i j => U i j‖ * (1 + (N:ℝ))^5 := by
      rw [norm_mul]
      exact mul_le_mul (hu t u) (hb u j) (norm_nonneg _) (norm_nonneg _)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => term u)
  change ‖∑ j, (U * B) t j * markAt a (.inl (l,j))‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have term (j : Fin 2) : ‖(U * B) t j * markAt a (.inl (l,j))‖ ≤
      2 * (‖fun i j => U i j‖ * (1 + (N:ℝ))^5) * (1 + (N:ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul (hmul j) (hm j) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => term j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)



set_option maxHeartbeats 2400000 in
theorem gridResetCost (k D : ℕ) (i j : κ → ι) (e : ℂ)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col ι κ → ℂ)
    (_hu : U.det ≠ 0) (_hx : x .scalar ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ N ≤ m^D,
      ‖resetOp k i j e x (unmarkedColumns V U)‖ ≤ exp ((m:ℝ)^4) ∧
      (∀ a : Node ι κ N, ‖gridReset k i j e U a‖ ≤ exp ((m:ℝ)^4)) ∧
      (∀ a : Node ι κ N, ‖tensorCLM k (pureColMatrix (ι := ι) (κ := κ)
        (U * fiveShears (shearAt a) * V⁻¹))‖ ≤ exp ((m:ℝ)^4)) := by
  filter_upwards [pure_cost_eventually ι κ k, reset_cost_eventually ι κ k,
    fixedExp ‖e‖, fixedExp ‖U.det⁻¹‖, fixedExp ‖(x .scalar)⁻¹‖, fixedExp ‖x‖,
    fixedExp ‖fun a b => U a b‖, fixedExp ‖fun a b => V⁻¹ a b‖,
    gridPolyExp (4 * ‖fun a b => U a b‖) 6 D, gridPolyExp 1 5 D,
    gridPolyExp 1 1 D] with m hp hr he hu hx hX hU hV hlog hB hN
  intro N hn
  refine ⟨hr i j e x (unmarkedColumns V U) he hx
    (fun a b => (norm_le_pi_norm x _).trans hX) ?_
    (fun a => (norm_le_pi_norm x _).trans hX) ?_, ?_, ?_⟩
  · intro a b
    exact (show ‖(0:ℂ)‖ ≤ 0 by simp).trans (exp_pos (m:ℝ)).le
  · intro a
    exact (show ‖(0:ℂ)‖ ≤ 0 by simp).trans (exp_pos (m:ℝ)).le
  · intro a
    unfold gridReset
    apply hr i j e (rawFrame U (fiveShears (shearAt a)) 0)
      (rawFrame U (fiveShears (shearAt a)) (markAt a)) he hu
    · intro l t
      simpa only [rawFrame, Pi.zero_apply, Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero, norm_zero] using (exp_pos (m:ℝ)).le
    · intro l t
      exact (gridLogBound U a l t).trans (hlog N hn)
    · intro l
      exact (show ‖(0:ℂ)‖ ≤ 0 by simp).trans (exp_pos (m:ℝ)).le
    · intro l
      change ‖((a (.inl (.inr l))).val : ℂ)‖ ≤ _
      rw [Complex.norm_natCast]
      have h : ((a (.inl (.inr l))).val : ℝ) ≤ (N:ℝ) := by
        exact_mod_cast (a (.inl (.inr l))).isLt.le
      have hh := hN N hn
      rw [one_mul, pow_one] at hh
      exact h.trans ((le_add_of_nonneg_left zero_le_one).trans hh)
  · intro a
    apply hp U _ V
    · intro l t
      exact (norm_le_pi_norm (U l) t).trans ((norm_le_pi_norm (fun u v => U u v) l).trans hU)
    · intro l t
      exact (gridShearBounds (fun z => a (.inr z)) l t).1.trans (by simpa using hB N hn)
    · intro l t
      exact (norm_le_pi_norm (V⁻¹ l) t).trans ((norm_le_pi_norm (fun u v => V⁻¹ u v) l).trans hV)

end Q484.JointCrystal

