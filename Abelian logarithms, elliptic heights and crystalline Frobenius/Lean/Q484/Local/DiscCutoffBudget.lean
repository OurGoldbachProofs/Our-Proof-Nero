import Mathlib

namespace Q484.Local
noncomputable section

def discCutoff (bitsMax d J : ℕ) (H δ prec : ℝ) : ℕ :=
  ⌈((bitsMax:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
    40*prec*Real.log 2) / Real.log 2⌉₊

theorem discCutoffBudget (bitsMax d J : ℕ) (H δ prec : ℝ) :
    (bitsMax:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
      40*prec*Real.log 2 ≤ ((discCutoff bitsMax d J H δ prec:ℝ)+1)*Real.log 2 := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

def discCutoffCost (H δ : ℝ) : ℝ :=
  let C := 41 * Real.log 2 + Real.log (max 1 H) + Real.log (1/δ)
  (3 + Real.log (1/δ)) * (C / Real.log 2 + 1) + C + 2

theorem discCutoffCost_nonneg (H δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    0 ≤ discCutoffCost H δ := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh := Real.log_nonneg (le_max_left (1:ℝ) H)
  have ht := Real.log_nonneg ((one_le_div hd).mpr hd1)
  dsimp only [discCutoffCost]
  positivity

set_option maxHeartbeats 800000 in
theorem discCutoffBounds (bitsMax d J : ℕ) (H δ prec : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hp : 0 ≤ prec) :
    let A := discCutoff bitsMax d J H δ prec
    ((3*A+2*J:ℕ):ℝ) ≤ discCutoffCost H δ * ((bitsMax:ℝ)+d+J+prec+1) ∧
    (bitsMax:ℝ)*Real.log 2 + d*Real.log (max 1 H) + ((A+J:ℕ):ℝ)*Real.log (1/δ) ≤
      discCutoffCost H δ * ((bitsMax:ℝ)+d+J+prec+1) := by
  intro A
  let S := (bitsMax:ℝ)+d+J+prec+1
  let C := 41 * Real.log 2 + Real.log (max 1 H) + Real.log (1/δ)
  let B := (bitsMax:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
    40*prec*Real.log 2
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh := Real.log_nonneg (le_max_left (1:ℝ) H)
  have ht := Real.log_nonneg ((one_le_div hd).mpr hd1)
  have hb0 : (0:ℝ) ≤ bitsMax := by positivity
  have hd0 : (0:ℝ) ≤ d := by positivity
  have hj0 : (0:ℝ) ≤ J := by positivity
  have hs : 1 ≤ S := by unfold S; linarith
  have hj : (J:ℝ) ≤ S := by unfold S; linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : B ≤ C*S := by
    have hm : (bitsMax:ℝ) ≤ S := by unfold S; linarith
    have hd' : (d:ℝ) ≤ S := by unfold S; linarith
    have hp' : prec ≤ S := by unfold S; linarith
    unfold B C
    linarith [mul_le_mul_of_nonneg_right hm hl.le, mul_le_mul_of_nonneg_right hd' hh,
      mul_le_mul_of_nonneg_right hj ht, mul_le_mul_of_nonneg_right hp' hl.le]
  have ha : (A:ℝ) ≤ (C / Real.log 2 + 1)*S := by
    calc
      (A:ℝ) ≤ B / Real.log 2 + 1 := (Nat.ceil_lt_add_one (div_nonneg hb hl.le)).le
      _ ≤ C*S / Real.log 2 + S := add_le_add (div_le_div_of_nonneg_right hc hl.le) hs
      _ = _ := by ring
  change _ ≤ ((3 + Real.log (1/δ)) * (C / Real.log 2 + 1) + C + 2)*S ∧
    _ ≤ ((3 + Real.log (1/δ)) * (C / Real.log 2 + 1) + C + 2)*S
  push_cast
  have hat := mul_le_mul_of_nonneg_left ha ht
  have hat0 := mul_nonneg ht (Nat.cast_nonneg (α := ℝ) A)
  have ha0 := Nat.cast_nonneg (α := ℝ) A
  have hp0 := mul_nonneg hp hl.le
  unfold B at hc hb
  constructor <;> linarith

end
end Q484.Local
