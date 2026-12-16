import Q484.Spectral.OrdinarySystem

namespace Q484.Spectral
open Real

variable {S : Type} [Fintype S] [DecidableEq S]
  (K : OrdinarySystem S) (D : S → Type) [∀ s, Fintype (D s)] [∀ s, Nonempty (D s)]
  (V : (∀ s, D s) → ℂ) (w : S → ℝ) (L diam : ℝ)

theorem starLogBound (hL : 0 ≤ L) (hd : 0 ≤ diam)
    (h : K.value D V ≤ ∏ s, w s) (hw : ∀ s, 1 ≤ w s)
    (hs : ∀ s, L * (log (w s) / log 2) ≤ diam * (log (Fintype.card (D s)) / log 2)) :
    L * (log (K.value D V) / log 2) ≤ diam * (log (Fintype.card (∀ s, D s)) / log 2) := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  rcases (K.nonneg D V).eq_or_lt with hz | hp
  · rw [← hz, log_zero, zero_div, mul_zero]
    have hc : (1 : ℝ) ≤ Fintype.card (∀ s, D s) := by
      exact_mod_cast (show 1 ≤ Fintype.card (∀ s, D s) from Fintype.card_pos)
    exact mul_nonneg hd (div_nonneg (log_nonneg hc) ht.le)
  have hw' : ∀ s ∈ Finset.univ, w s ≠ 0 := fun s _ => (zero_lt_one.trans_le (hw s)).ne'
  have hc : ∀ s ∈ Finset.univ, (Fintype.card (D s) : ℝ) ≠ 0 :=
    fun s _ => by positivity
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log hp h) ht.le) hL).trans ?_
  rw [log_prod hw', Fintype.card_pi, Nat.cast_prod, log_prod hc,
    Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun s _ => hs s)

/-- At the center there is no wire and the local weight is one. -/
theorem starLogBound_center (o : S) (hL : 0 ≤ L) (hd : 0 ≤ diam)
    (h : K.value D V ≤ ∏ s, w s) (hw : ∀ s, 1 ≤ w s) (ho : w o = 1)
    (hs : ∀ s, s ≠ o → L * (log (w s) / log 2) ≤ diam * (log (Fintype.card (D s)) / log 2)) :
    L * (log (K.value D V) / log 2) ≤ diam * (log (Fintype.card (∀ s, D s)) / log 2) := by
  apply starLogBound K D V w L diam hL hd h hw
  intro s
  by_cases he : s = o
  · subst s
    rw [ho, log_one, zero_div, mul_zero]
    have hc : (1 : ℝ) ≤ Fintype.card (D o) := by
      exact_mod_cast (show 1 ≤ Fintype.card (D o) from Fintype.card_pos)
    exact mul_nonneg hd (div_nonneg (log_nonneg hc) (log_nonneg (by norm_num)))
  · exact hs s he

end Q484.Spectral
