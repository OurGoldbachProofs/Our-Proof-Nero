import Q484.Compression.SeparatedGrid
import Q484.Readout.LabelGrid

namespace Q484.Upper
open Q484.Compression Q484.Readout
open scoped Classical

set_option maxHeartbeats 800000 in
theorem latticeFrequencyLimit {σ : Type} [Fintype σ] [DecidableEq σ] {full : Finset σ}
    {m n₀ N d M : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    {a : Fin n₀} {u : ↥full → Fin n₀ → ℂ} {ε : ℝ}
    (hm : 4 ≤ m) (hn : n₀ ≤ m) (hu : ∀ j i, ‖u j i‖ ≤ (2:ℝ)^(m^2))
    (hM : M ≤ 2^(m^2)) (hc : (gridFrequencySet N d q a).card ≤ 2^(m^2))
    (hw : ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (he : 3*ε ≤ 1) :
    ∀ j, ∀ x ∈ gridFrequencySet N d q a,
      ‖gridLabelB full u j x‖ + ((gridFrequencySet N d q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(x i : ℂ)‖ ≤
          (2:ℝ)^(m^4) := by
  intro j x hx
  let B := (2:ℝ)^(m^2)
  have hm2 : m ≤ m^2 := by nlinarith
  have hmB : (m:ℝ) ≤ B := by
    unfold B
    exact_mod_cast hm2.trans (Nat.lt_two_pow_self (n := m^2)).le
  have hb : (4:ℝ) ≤ B := le_trans (by exact_mod_cast hm : (4:ℝ) ≤ m) hmB
  have hb1 : 1 ≤ B := by linarith
  have hb0 : 0 ≤ B := by linarith
  have hnB : (n₀:ℝ) ≤ B := le_trans (by exact_mod_cast hn : (n₀:ℝ) ≤ m) hmB
  have hMB : (M:ℝ) ≤ B := by unfold B; exact_mod_cast hM
  have hcB : ((gridFrequencySet N d q a).card : ℝ) ≤ B := by unfold B; exact_mod_cast hc
  have hxB (i : Fin n₀) : ‖(x i : ℂ)‖ ≤ B := by
    refine le_trans ?_ hMB
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact_mod_cast (distinctFrequency_bound N q a t i).le.trans (hw i)
  have hsum : ∑ i, ‖(x i : ℂ)‖ ≤ B^2 := by
    calc
      _ ≤ ∑ _i : Fin n₀, B := Finset.sum_le_sum fun i _ => hxB i
      _ = (n₀:ℝ)*B := by simp
      _ ≤ B^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hnB hb0
  have hlabel : ‖gridLabelB full u j x‖ ≤ B^3 := by
    change ‖∑ i, (x i : ℂ) * u j i‖ ≤ B^3
    calc
      _ ≤ ∑ i, ‖(x i : ℂ) * u j i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖(x i : ℂ)‖ * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hu j i) (norm_nonneg _)
      _ ≤ B^3 := by rw [← Finset.sum_mul, pow_succ B 2]; exact mul_le_mul_of_nonneg_right hsum hb0
  have hbase : 2*(M:ℝ)+1 ≤ B^2 := by nlinarith
  have hpow : (2*(M:ℝ)+1)^n₀ ≤ (B^2)^m :=
    (pow_le_pow_left₀ (by positivity) hbase _).trans
      (pow_le_pow_right₀ (one_le_pow₀ hb1) hn)
  have hcoeff : ((gridFrequencySet N d q a).card : ℝ)^2 * (3*ε) ≤ B^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)) ?_
    rw [mul_one]
    exact pow_le_pow_left₀ (by positivity) hcB _
  rw [Fintype.card_fin]
  calc
    _ ≤ B^3 + B^2 * (B^2)^m * B^2 := by
      refine add_le_add hlabel (mul_le_mul ?_ hsum (by positivity) (by positivity))
      exact mul_le_mul hcoeff hpow (by positivity) (by positivity)
    _ = B^3 + B^(4+2*m) := by rw [← pow_mul B 2 m, ← pow_add B 2 (2*m), ← pow_add B (2+2*m) 2, show 2+2*m+2 = 4+2*m by omega]
    _ ≤ B^(4+2*m) + B^(4+2*m) :=
      add_le_add (pow_le_pow_right₀ hb1 (by omega : 3 ≤ 4+2*m)) le_rfl
    _ ≤ B^(5+2*m) := by
      rw [show 5+2*m = 4+2*m+1 by omega, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ B by linarith) (pow_nonneg hb0 (4+2*m))]
    _ ≤ B^(m^2) := pow_le_pow_right₀ hb1 (by nlinarith)
    _ = (2:ℝ)^(m^4) := by unfold B; rw [← pow_mul, show m^2*m^2 = m^4 by ring]

end Q484.Upper

