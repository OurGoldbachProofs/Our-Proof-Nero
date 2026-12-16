import Q484.Smooth.GlobalProperBound
import Q484.Upper.NodeSelections

namespace Q484.Upper
open Q484.Compression Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem rawSmall {n : ℕ} {t : ℝ} (h : (n:ℝ) ≤ t) :
    (n:ℝ) ≤ (2:ℝ)^t := by
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [← Real.rpow_natCast] at hn
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)

private theorem rawFactor {t x y : ℝ} {n : ℕ} (ht : 12 ≤ t)
    (hn : (n:ℝ) ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ (2:ℝ)^t) (hy' : y ≤ (2:ℝ)^t) :
    (x*y+1)^n ≤ (2:ℝ)^((5/2)*t^2) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have ht0 : 0 ≤ t := by linarith
  have h : x*y+1 ≤ (2:ℝ)^((5/2)*t) := by
    have hm := mul_le_mul hx' hy' hy (Real.rpow_pos_of_pos h2 t).le
    rw [← Real.rpow_add h2] at hm
    refine le_trans (b := (2:ℝ)^((t+t)+1)) ?_
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [Real.rpow_add h2, Real.rpow_one]
    linarith [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ t+t by positivity)]
  refine (pow_le_pow_left₀ (by positivity) h n).trans ?_
  rw [← Real.rpow_mul_natCast h2.le]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hn ht0]

theorem rawProperGrowth (α β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    {d m J : ℕ} {t b : ℝ} (ht : 12 ≤ t)
    (ha : (Fintype.card α:ℝ) ≤ t) (hb : (Fintype.card β:ℝ) ≤ t)
    (hd : (d:ℝ) ≤ t) (hf : (Fintype.card (α → β):ℝ) ≤ t)
    (hj : (J:ℝ) ≤ m*t) (hb0 : 0 ≤ b) (hb' : b ≤ (2:ℝ)^t) :
    globalProperEntryBound α β d m J b ≤ (2:ℝ)^((m:ℝ)*t^4) := by
  let full := fullSelectionIndices α (β × Fin d)
  let F := collapsedFull ↥(fullᶜ) (α → β)
  have h2 : (0:ℝ) < 2 := by norm_num
  have ht0 : 0 ≤ t := by linarith
  have hf' : (F.card:ℝ) ≤ t := by simpa only [F, collapsedFull, Finset.card_map,
    Finset.card_univ] using hf
  have hcard : (Fintype.card ↥(fullᶜ):ℝ) ≤ (2:ℝ)^((5/2)*t^2) := by
    have h := (Fintype.card_le_of_injective (fun i : ↥(fullᶜ) => i.val)
      Subtype.val_injective).trans (selectionCardBound α (β × Fin d))
    rw [Fintype.card_prod, Fintype.card_fin] at h
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    exact h'.trans (rawFactor ht ha (by positivity) (by positivity) (rawSmall hb) (rawSmall hd))
  have hf'' : (Fintype.card (α → β):ℝ) ≤ (2:ℝ)^((5/2)*t^2) :=
    (rawSmall hf).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
  have hbase : max 1 ((Fintype.card (↥(fullᶜ) ⊕ (α → β)):ℝ) *
      ((d:ℝ)*b+1)^Fintype.card α) ≤ (2:ℝ)^(6*t^2) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [Fintype.card_sum, Nat.cast_add]
    refine (mul_le_mul (add_le_add hcard hf'') (rawFactor ht ha (Nat.cast_nonneg d)
      hb0 (rawSmall hd) hb') (by positivity) (by positivity)).trans ?_
    rw [← two_mul]
    nth_rw 1 [← Real.rpow_one 2]
    simp only [← Real.rpow_add h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  let n := J + F.card*(m-1) - 1
  have hn : (n:ℝ) ≤ 2*m*t := by
    have h : n ≤ J + F.card*m := (Nat.sub_le _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    linarith [mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg (α := ℝ) m)]
  refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hbase n).trans ?_
  rw [← Real.rpow_mul_natCast h2.le]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 6*t^2 by positivity),
    mul_le_mul_of_nonneg_right (show 12 ≤ t by linarith) (show 0 ≤ (m:ℝ)*t^3 by positivity)]

end Q484.Upper
