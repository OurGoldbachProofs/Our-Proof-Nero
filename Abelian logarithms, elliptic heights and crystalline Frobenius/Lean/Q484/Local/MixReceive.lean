import Q484.PositiveSection.LetterMixWords
import Q484.Local.ReceivingCorrection

namespace Q484.Local
open Q484.PositiveSection Q484.Smooth Q484.Compression Q484.Corners
set_option synthInstance.maxSize 4096

section
variable {K L : Type*} [Field K] [NormedField L]
theorem maskReceive {X : Type*} [Fintype X] (σ : K →+* L)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {A C : Matrix X X K} {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D)
    (ha : ∀ i j, ‖σ (A i j)‖ ≤ B) (hc : ∀ i j, ‖σ (C i j)‖ ≤ D) :
    ∀ i j, ‖σ ((A * C) i j)‖ ≤ B * D := by
  intro i j
  rw [Matrix.mul_apply, map_sum]
  apply receiving_sum ultra _ (mul_nonneg hb hd)
  intro k
  rw [map_mul, norm_mul]
  exact mul_le_mul (ha i k) (hc k j) (norm_nonneg _) hb

theorem letterTensorReceive (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
    {R G : Type} [Fintype R] [DecidableEq R] [Fintype G] {d J : ℕ}
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (σ : K →+* L) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ r i j, ‖σ ((Z r * U) i j)‖ ≤ B) :
    ∀ i j, ‖σ ((globalBlocks (fun _ : Λ => globalShiftJointField T Z) *
      globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) i j)‖ ≤
      B ^ Fintype.card R := by
  rw [← letterTensorMul]
  rintro ⟨l,x⟩ ⟨k,y⟩
  by_cases he : l = k
  · subst k
    have hx : ‖σ (globalShiftJointField T (fun r => Z r * U) x y)‖ ≤ B ^ Fintype.card R := by
      rw [globalShiftJointField_apply]
      split
      · rw [map_prod, norm_prod]
        refine le_trans (b := ∏ _ : R, B) ?_ (by simp)
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => h r _ _)
      · simp [pow_nonneg hb]
    simpa [globalBlocks, Matrix.blockDiagonal_apply] using hx
  · simp [globalBlocks, Matrix.blockDiagonal_apply, he, pow_nonneg hb]
end

set_option maxHeartbeats 3200000 in
theorem mixReceive (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
    {R G K S F : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Field K] {L : Type*} [NormedField L] {d J : ℕ}
    (Z : S → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (A : F → Matrix (Λ × ((T × (R → G)) × (R → JetIndex d J)))
      (Λ × ((T × (R → G)) × (R → JetIndex d J))) K)
    (σ : K →+* L) {w : ℝ} (hw : 0 ≤ w)
    (hcase : ∀ f, (∃ pick : R → S, A f = globalBlocks
      (fun _ : Λ => globalShiftJointField T (fun b => Z (pick b)))) ∨
      (∀ i j, ‖σ (A f i j)‖ ≤ (2:ℝ)^w))
    (hx : (Fintype.card (Λ × ((T × (R → G)) × (R → JetIndex d J))) : ℝ) ≤ (2:ℝ)^w)
    (hall : ∀ (i : Option S) j k,
      ‖σ ((Option.elim i 1 Z * U) j k)‖ ≤ (2:ℝ)^w)
    (f : F) (p q : Λ × ((T × (R → G)) × (R → JetIndex d J))) :
    ‖σ ((A f * globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) p q)‖ ≤
      (2:ℝ)^w * (2:ℝ)^w * ((2:ℝ)^w)^Fintype.card R := by
  have hp : 1 ≤ (2:ℝ)^w := Real.one_le_rpow (by norm_num) hw
  have hs := zero_le_one.trans hp
  rcases hcase f with ⟨pick,hpick⟩ | ha
  · rw [hpick]
    have hm := letterTensorReceive Λ T (fun b => Z (pick b)) U σ hs
      (fun b => hall (some (pick b)))
    exact (hm p q).trans
      (le_mul_of_one_le_left (pow_nonneg hs _) (one_le_mul_of_one_le_of_one_le hp hp))
  · have hc := letterTensorReceive Λ T
      (fun _ : R => (1 : Matrix (JetIndex d J × G) (JetIndex d J × G) K)) U σ hs
      (fun _ => hall none)
    rw [letterTensorOne, one_mul] at hc
    rw [Matrix.mul_apply, map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _i : Λ × ((T × (R → G)) × (R → JetIndex d J)),
      (2:ℝ)^w * ((2:ℝ)^w)^Fintype.card R) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul (ha p i) (hc i q) (norm_nonneg _) hs
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc ((2:ℝ)^w)]
      exact mul_le_mul_of_nonneg_right hx (by positivity)

end Q484.Local
