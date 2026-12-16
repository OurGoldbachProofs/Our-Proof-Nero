import Q484.Spectral.LaurentInterpolate

namespace Q484.Spectral
open Real

noncomputable def laurentNodes (L : ℕ) (j : Fin (2 * L + 1)) : ℂ :=
  (j.val : ℂ) + 1

theorem laurentNodes_injective (L : ℕ) : Function.Injective (laurentNodes L) := by
  intro j k h
  unfold laurentNodes at h
  exact Fin.ext (Nat.cast_injective (add_right_cancel h))

theorem laurentNodes_ne_zero (L : ℕ) (j : Fin (2 * L + 1)) : laurentNodes L j ≠ 0 := by
  unfold laurentNodes
  have h : ((j.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simpa using h

theorem laurentNodes_log {L N : ℕ} (hL : L ≤ 2 ^ N) :
    log (Fintype.card (Fin (2 * L + 1))) / log 2 ≤ (N : ℝ) + 2 := by
  rw [Fintype.card_fin, div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
  have h : 2 * L + 1 ≤ 2 ^ (N + 2) := by
    rw [pow_add]
    have hp : 0 < (2 : ℕ) ^ N := by positivity
    omega
  have hc : ((2 * L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 2) := by exact_mod_cast h
  have hl := log_le_log (by positivity) hc
  rw [log_pow] at hl
  push_cast at hl
  push_cast
  exact hl

private theorem node_budget {N : ℕ} {a U r : ℝ} (hr : r ≤ 2 * (N : ℝ) + 3) (ha : 0 ≤ a)
    (hU : 2 ≤ U) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2) :
    1 + a * (log 3 / log 2) + a * r < U ^ 60 / 4 := by
  have h3 : log 3 / log 2 ≤ 2 := by
    rw [div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
    have h := log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
    rw [log_pow] at h
    norm_num at h
    exact h
  have h4 : 1 ≤ U ^ 4 := one_le_pow₀ (by linarith)
  have h24 : U ^ 2 ≤ U ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
  have h54 : 64 ≤ U ^ 54 := calc
    (64 : ℝ) = 2 ^ 6 := by norm_num
    _ ≤ U ^ 6 := pow_le_pow_left₀ (by norm_num) hU _
    _ ≤ U ^ 54 := pow_le_pow_right₀ (by linarith) (by decide)
  have h60 : 64 * U ^ 4 ≤ U ^ 60 := calc
    64 * U ^ 4 ≤ U ^ 54 * U ^ 4 := mul_le_mul_of_nonneg_right h54 (by positivity)
    _ = U ^ 58 := by rw [← pow_add]
    _ ≤ U ^ 60 := pow_le_pow_right₀ (by linarith) (by decide)
  have hprod := mul_le_mul haU hN (Nat.cast_nonneg N) (sq_nonneg U)
  linarith [mul_le_mul_of_nonneg_left h3 ha,
    mul_le_mul_of_nonneg_left hr ha]

theorem laurentNodes_budget {L N : ℕ} {a U : ℝ} (hL : L ≤ 2 ^ N) (ha : 0 ≤ a)
    (hU : 2 ≤ U) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2) :
    1 + a * (log 3 / log 2) + a * (log (Fintype.card (Fin (2 * L + 1))) / log 2) <
      U ^ 60 / 4 := by
  apply node_budget _ ha hU haU hN
  linarith [laurentNodes_log hL, Nat.cast_nonneg (α := ℝ) N]

theorem gaussianNodes_budget {L N : ℕ} {a U : ℝ} (hL : L ≤ 2 ^ N) (ha : 0 ≤ a)
    (hU : 2 ≤ U) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2) :
    1 + a * (log 3 / log 2) + a * (log (Fintype.card (Fin (2 * L + 1) × Bool)) / log 2) <
      U ^ 60 / 4 := by
  apply node_budget _ ha hU haU hN
  rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by rw [Fintype.card_fin]; positivity) (by norm_num), add_div,
    div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  linarith [laurentNodes_log hL, Nat.cast_nonneg (α := ℝ) N]

theorem sampleNodes_budget {J : Type*} [Fintype J] [Nonempty J]
    {L N : ℕ} {a U : ℝ} (hL : L ≤ 2 ^ N) (hJ : Fintype.card J ≤ 2 ^ N) (ha : 0 ≤ a)
    (hU : 2 ≤ U) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2) :
    1 + a * (log 3 / log 2) +
      a * (log (Fintype.card ((Fin (2 * L + 1) × Bool) × J)) / log 2) < U ^ 60 / 4 := by
  apply node_budget _ ha hU haU hN
  have hj : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog : log (Fintype.card J) / log 2 ≤ (N : ℝ) := by
    rw [div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2)), ← log_pow]
    exact log_le_log hj (by exact_mod_cast hJ)
  rw [Fintype.card_prod, Nat.cast_mul, log_mul (by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    positivity) hj.ne', add_div, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, log_mul (by rw [Fintype.card_fin]; positivity)
      (by norm_num), add_div, div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  linarith [laurentNodes_log hL]

end Q484.Spectral
