import LebBase
open Real MeasureTheory
open scoped Real
namespace Leb
variable {n : ℕ}

private theorem integralCosNat (m : ℕ) :
    (∫ t in -π..π, cos (m * t)) = if m = 0 then 2 * π else 0 := by
  by_cases hm : m = 0
  · simp [hm]; ring
  rw [ite_eq_right hm]
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => sin (m * s) / m) (cos (m * t)) t := by
    intro t
    convert (((hasDerivAt_id' t).const_mul (m : ℝ)).sin.div_const (m : ℝ)) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [Real.sin_nat_mul_pi]

private noncomputable def wave (x : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ) (t : ℝ) :=
  sin t * (∏ j ∈ s, (cos t - x j)) * sin ((k+1:ℝ)*t)

private theorem waveInt (x : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ) :
    IntervalIntegrable (wave x s k) volume (-π) π := by
  apply Continuous.intervalIntegrable
  unfold wave
  fun_prop

private theorem waveIntegral (x : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ) (hk : s.card ≤ k) :
    (∫ t in -π..π, wave x s k t) = if s.card = k then π / 2^k else 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have eq : wave x ∅ k = fun t => (cos ((k:ℝ)*t) - cos (((k+2:ℕ):ℝ)*t))/2 := by
      funext t
      simp only [wave, Finset.prod_empty, mul_one, Nat.cast_add, Nat.cast_ofNat]
      rw [show (k:ℝ)*t = (k+1:ℝ)*t - t by ring, show (k+2:ℝ)*t = (k+1:ℝ)*t + t by ring,
        cos_sub, cos_add]
      ring
    rw [eq,intervalIntegral.integral_div,intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integralCosNat, integralCosNat]
    by_cases h : k = 0
    · simp [h]
    · simp [h,Ne.symm h]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hk ⊢
    cases k with
    | zero => omega
    | succ k =>
      have eq : wave x (insert i s) (k+1) = fun t =>
          (wave x s k t + wave x s (k+2) t) / 2 - x i * wave x s (k+1) t := by
        funext t
        simp only [wave,Finset.prod_insert hi,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
        rw [show (k+1:ℝ)*t = (k+1+1:ℝ)*t - t by ring,
          show (k+2+1:ℝ)*t = (k+1+1:ℝ)*t + t by ring, sin_sub, sin_add]
        ring
      rw [eq, intervalIntegral.integral_sub
        (((waveInt x s k).add (waveInt x s (k+2))).div_const 2)
        ((waveInt x s (k+1)).const_mul _), intervalIntegral.integral_div,
        intervalIntegral.integral_add (waveInt x s k) (waveInt x s (k+2)),
        intervalIntegral.integral_const_mul, ih k (by omega), ih (k+2) (by omega),
        ih (k+1) (by omega), ite_eq_right (show s.card ≠ k+2 by omega),
        ite_eq_right (show s.card ≠ k+1 by omega)]
      by_cases e : s.card = k <;> simp [e,pow_succ] <;> ring

theorem massA_lower (hn : 2 ≤ n) {x : Fin n → ℝ} (_hx : Interior x) : π / 2 ≤ massA x := by
  have eq : (∫ t in -π..π, (2:ℝ)^(n-1) * wave x Finset.univ n t) = π / 2 := by
    rw [intervalIntegral.integral_const_mul, waveIntegral x Finset.univ n (by simp)]
    simp only [Finset.card_univ,Fintype.card_fin,ite_true]
    have h : (2:ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [h]; field_simp
  rw [← eq,massA]
  apply intervalIntegral.integral_mono (by linarith [Real.pi_pos] : -π ≤ π)
    ((waveInt x Finset.univ n).const_mul _) (Continuous.intervalIntegrable (by unfold density p nodal; fun_prop) _ _)
  intro t
  dsimp only
  rw [show (2:ℝ)^(n-1) * wave x Finset.univ n t = sin t * p x t * sin ((n+1:ℝ)*t) by unfold wave p nodal; ring]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
#print axioms massA_lower
end Leb
