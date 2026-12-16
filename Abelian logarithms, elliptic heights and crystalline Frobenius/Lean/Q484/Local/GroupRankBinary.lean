import Q484.Local.GroupRankScalar

namespace Q484.Local
open NumberField

variable {F G D S : Type} [Field F] [NumberField F] [Fintype G] [Fintype D]
  {t : G → ℕ}

/-- Weighted binary log⁺ bounds for a single row. One may use the
actual local maxima for f and a. The finite sum of nonnegative terms
is bounded precisely when every finite partial sum is bounded. -/
def groupRowBits (P : F → Prop) (H : ℝ) : Prop :=
  ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
    (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
    (∀ (v : FinitePlace F) x, P x → v x ≤ (2 : ℝ) ^ f v) ∧
    (∀ (v : InfinitePlace F) x, P x → ‖v.embedding x‖ ≤ (2 : ℝ) ^ a v) ∧
    ∀ s, coefficientCost s f a ≤ H

theorem groupRowBits.envelope {P : F → Prop} {H : ℝ} (h : groupRowBits P H) :
    jointEnvelope P (H * Real.log 2) := by
  obtain ⟨f,a,hf,ha,hfin,hinf,hcost⟩ := h
  have h2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  refine ⟨fun v => f v * Real.log 2, fun v => a v * Real.log 2,
    fun v => mul_nonneg (hf v) h2, fun v => mul_nonneg (ha v) h2, ?_, ?_, ?_⟩
  · intro v x hx
    dsimp only
    rw [mul_comm (f v), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hfin v x hx
  · intro v x hx
    dsimp only
    rw [mul_comm (a v), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hinf v x hx
  · intro s
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcost s) h2)
    simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc, le_refl]

set_option maxHeartbeats 2400000 in
theorem groupRankBinary {I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
    [DecidableEq D] (fw : fullBallApproximation F)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, groupRowBits (F := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (hb : ∀ l, 0 ≤ b l) (ha : ∀ l, 0 ≤ a l)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      l (raw u g (i,k) (i,r)) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ a l) :
    ∃ C : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      (∀ g, (1 - C g).rank ≤ c * Fintype.card D) ∧
      (1 - sumGrid idx C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      (∀ (l : FinitePlace F) (u : S) i j,
        l ((sumGrid idx (raw u) * sumGrid idx C) i j) ≤
          max (l ((2 : F) ^ (⌈(T : ℝ) * H + Real.logb 2 ((Module.finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1)))⁻¹
            ((2 : ℝ) ^ b l * (l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j,
        ‖l.embedding ((sumGrid idx (raw u) * sumGrid idx C) i j)‖ ≤
          (2 : ℝ) ^ a l * (2 * (T : ℝ)) ^ (3*c+2)) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simpa only [groupRankBits, mul_div_cancel_right₀ _ h2.ne'] using
    groupRankScalar fw T c hT ht idx raw block (H * Real.log 2)
      (mul_nonneg hh h2.le) (fun g i => (hrow g i).envelope)
      b a hb ha bad bad' hc hc' reg reg'

end Q484.Local

