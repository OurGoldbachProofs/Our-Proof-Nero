import Q484.Quant.DiscCard
import Q484.Tensor.SliceStream

namespace Q484.Quant
open Q484.Smooth Q484.Tensor

private theorem word_path_sqrt {H m N s t U : ℕ} (hu : 8 ≤ U) (hb : m*s ≤ U)
    (ht : t ≤ U^100) (hw : Fintype.card (sliceData H m N s) ≤ 2^U) :
    Real.sqrt (Fintype.card (SlicePaths H m N s t)) ≤ (2:ℝ)^(U^110) := by
  rw [Fintype.card_congr (sliceStreams H m N s t)]
  exact (disc_card_tail (I := Empty) (J := Empty) (T := Empty) hu hb ht hw
    (by simp) (by simp)).1

set_option maxHeartbeats 800000 in
theorem word_epsilon {H m N s t U : ℕ} (hu : 8 ≤ U) (hb : m*s ≤ U)
    (ht : t ≤ U^100) (hw : Fintype.card (sliceData H m N s) ≤ 2^U) :
    let ε := 1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2)
    Real.sqrt (Fintype.card (SlicePaths H m N s t)) * (t * ε * (1 + ε)^t) ≤
      (2:ℝ)^(-((U:ℝ)^390)) := by
  intro ε
  have h1 : 1 ≤ U := by omega
  have htest : Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) ≤ (2:ℝ)^(U^110) := by
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum
      (g := fun _ => (1:ℝ)) (fun a _ => ?_))) ?_
    · unfold exactTest
      split_ifs <;> norm_num
    · have h := word_path_sqrt hu hb (show 1 ≤ U^100 from one_le_pow₀ h1) hw
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, SlicePaths,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one, mul_assoc] using h
  have he : ε ≤ (2:ℝ)^(U^110) / (2:ℝ)^(U^400) := by
    unfold ε
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right htest (by positivity)
  have he0 : 0 ≤ ε := by unfold ε; positivity
  have he1 : 1 + ε ≤ 2 := by
    have h := he.trans ((div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right h1 (by decide))))
    linarith
  have ht' := ht.trans (Nat.pow_le_pow_right h1 (by decide : 100 ≤ 110))
  have htr : (t:ℝ) ≤ (2:ℝ)^(U^110) := by
    exact_mod_cast ht'.trans (Nat.lt_two_pow_self (n := U^110)).le
  have hex : U^110 + U^110 + U^110 + t + U^390 ≤ U^400 := by
    have h := Nat.pow_le_pow_right h1 (by decide : 110 ≤ 390)
    have h' := Nat.mul_le_mul_left (U^390) hu
    rw [← pow_succ] at h'
    have h'' := Nat.pow_le_pow_right h1 (by decide : 390+1 ≤ 400)
    omega
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Nat.cast_pow, Real.rpow_natCast, ← one_div]
  calc
    _ ≤ (2:ℝ)^(U^110) * ((2:ℝ)^(U^110) * ((2:ℝ)^(U^110) / (2:ℝ)^(U^400)) *
        (2:ℝ)^t) := by
      have hs := word_path_sqrt hu hb ht hw
      gcongr
    _ = (2:ℝ)^(U^110 + U^110 + U^110 + t) / (2:ℝ)^(U^400) := by
      simp only [pow_add]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hex

end Q484.Quant
