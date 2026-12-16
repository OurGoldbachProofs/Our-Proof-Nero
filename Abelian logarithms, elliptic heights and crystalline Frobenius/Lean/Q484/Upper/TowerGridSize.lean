import Q484.Upper.NodeSelectionScale
import Q484.Compression.CollapsedRank
import Q484.Scales.Absorption

namespace Q484.Upper
open Q484.Compression Q484.Scales Filter
open scoped Classical

theorem towerGridSize {m D : ℕ → ℕ} (scale : PaperScale m D) (k d : ℕ)
    {c : ℝ} (hc : 2*((k:ℝ)+65) ≤ c) :
    ∀ᶠ i in atTop,
      let β := Fin ⌈X (m i)^3⌉₊
      let S := allSelections (Fin k) (β × Fin d)
      let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let F := collapsedFull P (Fin k → β)
      let R₀ := smoothR (m i)
      let z := 10*c
      12 ≤ R₀ ∧ 0 ≤ z ∧
      (Fintype.card (P ⊕ (Fin k → β)) : ℝ) ≤ (2:ℝ)^(R₀^z) ∧
      (Fintype.card ↥S : ℝ) ≤ (2:ℝ)^(R₀^z) ∧
      (jetOrder (m i):ℝ) ≤ (m i:ℝ)*R₀^z ∧ (F.card:ℝ) ≤ R₀^z ∧
      4 ≤ m i ∧ (m i:ℝ)*R₀^z ≤ (((m i)^3:ℕ):ℝ) ∧
      R₀ ≤ (⌈R₀⌉₊:ℝ) ∧ 12 ≤ R₀^z := by
  have hz : 41 ≤ 10*c := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  filter_upwards [nodeSelectionScale scale (Fin d) k zero_lt_one zero_lt_one,
    nodeSelectionScale scale Unit k zero_lt_one zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 12),
    scale.m_top.eventually (eventually_ge_atTop 4),
    scale.precision_square 0 (10*c)] with i hs hu hr hm hpoly
  intro β S P F R₀ z
  change 12 ≤ R₀ at hr
  change 41 ≤ z at hz
  have hr₁ : 1 ≤ R₀ := by linarith
  have hS : (Fintype.card ↥S : ℝ) ≤ R₀ := by
    simpa only [Real.rpow_one] using hs.1
  have hP : (Fintype.card P : ℝ) ≤ R₀ :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans hS
  have hF : (Fintype.card (Fin k → β) : ℝ) ≤ R₀ := by
    have hfull : fullSelections (Fin k) (β × Unit) ⊆ allSelections (Fin k) (β × Unit) :=
      fun x hx => (mem_allSelections x).mpr ((mem_fullSelections_iff x).mp hx).1
    have hh := Finset.card_le_card hfull
    rw [card_fullSelections, Fintype.card_prod, Fintype.card_unit, mul_one] at hh
    rw [Fintype.card_fun]
    refine (Nat.cast_le.mpr hh).trans ?_
    simpa only [Real.rpow_one, Fintype.card_coe] using hu.1
  have h2 : R₀ + R₀ ≤ R₀^z := by
    have ht := Real.rpow_le_rpow_of_exponent_le hr₁ (show (2:ℝ) ≤ z by linarith)
    rw [Real.rpow_two] at ht
    exact le_trans (by nlinarith) ht
  have hsmall : R₀ ≤ R₀^z := by linarith
  have expBound (n : ℕ) (hn : (n:ℝ) ≤ R₀^z) : (n:ℝ) ≤ (2:ℝ)^(R₀^z) := by
    have h : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    rw [← Real.rpow_natCast] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn)
  refine ⟨hr, by linarith, expBound _ ?_, expBound _ (hS.trans hsmall), ?_, ?_, hm, ?_,
    Nat.le_ceil _, hr.trans hsmall⟩
  · rw [Fintype.card_sum, Nat.cast_add]
    exact (add_le_add hP hF).trans h2
  · have hm₁ : 1 ≤ (m i:ℝ) := by exact_mod_cast (show 1 ≤ m i by omega)
    have h₄₀ : 1 ≤ R₀^(40:ℕ) := one_le_pow₀ hr₁
    have ht := Real.rpow_le_rpow_of_exponent_le hr₁ (show ((41:ℕ):ℝ) ≤ z by norm_num; exact hz)
    rw [Real.rpow_natCast, pow_succ] at ht
    have ha : 1 ≤ (m i:ℝ)*R₀^(40:ℕ) := one_le_mul_of_one_le_of_one_le hm₁ h₄₀
    refine (Nat.ceil_lt_add_one (show 0 ≤ (m i:ℝ)*R₀^(40:ℕ) by linarith)).le.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    rw [← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ R₀ by linarith) (show 0 ≤ (m i:ℝ)*R₀^(40:ℕ) by linarith)]
  · unfold F collapsedFull
    rw [Finset.card_map, Finset.card_univ]
    exact hF.trans hsmall
  · simp only [precision, mul_zero, Real.rpow_zero, mul_one] at hpoly
    rw [Nat.cast_pow]
    exact hpoly.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m i by omega)) (by decide : 2 ≤ 3))

end Q484.Upper
