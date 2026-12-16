import Q484.Upper.RawLetterBounds

namespace Q484.TraceNext
open Q484.Corners Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000

variable (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
local notation "S₀" => (fullSelectionIndices α (β × γ))
local notation "P₀" => ↥(S₀ᶜ)
local notation "F₀" => (collapsedFull P₀ (α → β))

/-- The powered coordinate estimate in directedInstall already accounts
for the number of factors. Each jet costs at most four binary log bounds. -/
theorem cornerFinal {m J : ℕ} {R₀ e z U H : ℝ}
    (hR : 12 ≤ R₀) (hz : 2*e+1 ≤ z) (hu : 0 ≤ U)
    (hP : U^Fintype.card α ≤ (2:ℝ)^(R₀^e))
    (hs : (Fintype.card (P₀ ⊕ (α → β)):ℝ) ≤ 2^(R₀^e))
    (hκ : (Fintype.card ↥(allSelections α (β × γ)):ℝ) ≤ 2^(R₀^e))
    (hH' : H ≤ 2^(R₀^e)) (hj : (J:ℝ) ≤ m*R₀^e) (hf : ((F₀).card:ℝ) ≤ R₀^e) :
    0 ≤ cornerEntryBound α β γ m J U H ∧
    cornerEntryBound α β γ m J U H ≤ (2:ℝ)^((m:ℝ)*R₀^z) := by
  let t := R₀^e
  have hr : 0 < R₀ := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hr _
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hc : (Fintype.card ↥S₀:ℝ) ≤ 2^t := by
    have hh : Fintype.card ↥S₀ ≤ Fintype.card ↥(allSelections α (β × γ)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact ((Nat.cast_le (α := ℝ)).mpr hh).trans hκ
  have hinner : max 1 (max (U^Fintype.card α)
      ((Fintype.card ↥S₀:ℝ) * U^Fintype.card α * H)) ≤ (2:ℝ)^(t+t+t) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) (max_le
      (hP.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change t ≤ t+t+t; linarith))) ?_)
    rw [Real.rpow_add h₂, Real.rpow_add h₂]
    refine (mul_le_mul_of_nonneg_left hH' (by positivity :
      0 ≤ (Fintype.card ↥S₀:ℝ) * U^Fintype.card α)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc hP (pow_nonneg hu _) (by positivity))
      (by positivity)
  let K := J + (F₀).card*(m-1)-1
  have hk : (K:ℝ) ≤ 2*m*t := by
    have h : K ≤ J + (F₀).card*m := (Nat.sub_le _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    change (J:ℝ) ≤ m*t at hj
    change ((F₀).card:ℝ) ≤ t at hf
    linarith only [h', hj, mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) m)]
  unfold cornerEntryBound
  constructor
  · exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine le_trans (b := ((2:ℝ)^(t+(t+t+t)))^K) ?_ ?_
  · apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [Real.rpow_add h₂]
    exact mul_le_mul hs hinner (zero_le_one.trans (le_max_left _ _)) (by positivity)
  rw [← Real.rpow_mul_natCast h₂.le]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ (t+(t+t+t)) * (2*m*t) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = (m:ℝ)*(t*t*8) := by ring
    _ ≤ (m:ℝ)*(t*t*R₀) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Nat.cast_nonneg _)
    _ = (m:ℝ)*R₀^(2*e+1) := by
      unfold t; rw [two_mul, Real.rpow_add hr, Real.rpow_one, Real.rpow_add hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hz) (Nat.cast_nonneg _)

end Q484.TraceNext
