import Q484.MovingCompare.CostCard

namespace Q484.MovingCompare
set_option maxHeartbeats 1500000

theorem round_size {u a k : ℕ} {N : ℝ} (hak : k+1 ≤ a) (ha : a ≤ 2^u)
    (hN : N ≤ (2 : ℝ)^u) :
    (∀ ρ : ℕ, (ρ : ℝ) ≤ (2 : ℝ)^u →
      let T := 2*((a+k+1 : ℕ) : ℝ)
      T+T + ρ * (T*T) ≤ (2 : ℝ)^(3*u+6)) ∧
    2*((a+k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^((u : ℝ)+2) ∧
    N * (2 : ℝ)^(3*u+6) ≤ (2 : ℝ)^(4*(u : ℝ)+6) := by
  let T := 2*((a+k+1 : ℕ) : ℝ)
  have ht : 0 ≤ T := by unfold T; positivity
  have hT : T ≤ (2 : ℝ)^(u+2) := by
    unfold T
    exact_mod_cast (show 2*(a+k+1) ≤ 2^(u+2) by rw [pow_add]; omega)
  refine ⟨?_,?_,?_⟩
  · intro ρ hρ
    change T+T+ρ*(T*T) ≤ _
    have hl : T+T ≤ (2 : ℝ)^(3*u+4) := by
      rw [← mul_two]
      refine (mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hr : (ρ : ℝ)*(T*T) ≤ (2 : ℝ)^(3*u+4) := by
      refine (mul_le_mul hρ (mul_le_mul hT hT ht (by positivity))
        (mul_nonneg ht ht) (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    refine (add_le_add hl hr).trans ?_
    rw [← mul_two, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [show (u : ℝ)+2 = ((u+2 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
    exact hT
  · rw [show 4*(u : ℝ)+6 = ((4*u+6 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem round_amp (t : ℕ) {W : ℝ} (hw : 0 ≤ W) :
    (t : ℝ) * ((2 : ℝ)^W + 1) ^ (t - 1) ≤ (2 : ℝ)^((W+2)*t) := by
  have ht : (t : ℝ) ≤ (2 : ℝ)^t := by
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have hR : 1 ≤ (2 : ℝ)^W + 1 := le_add_of_nonneg_left (by positivity)
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show W+2 = 1+(W+1) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_one, mul_pow]
  exact mul_le_mul ht ((pow_le_pow_right₀ hR (Nat.sub_le t 1)).trans
    (pow_le_pow_left₀ (by positivity) (digit_hR hw) t)) (by positivity) (by positivity)

end Q484.MovingCompare
