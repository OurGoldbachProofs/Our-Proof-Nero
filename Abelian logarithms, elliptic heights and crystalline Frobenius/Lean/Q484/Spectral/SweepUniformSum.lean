import Q484.Spectral.SystemBounds
import Q484.Spectral.SystemZero

namespace Q484.Spectral
open Real
open scoped Classical

/-- Mesh selector bound at every fixed ordinary functional.  Zero
summands need no logarithmic bound. -/
theorem sweepUniformSum {S J : Type} [Fintype S] [Fintype J] [Nonempty J]
    (P : OrdinarySystem S) (D : S → Type) [∀ i, Fintype (D i)]
    (V : J → (∀ i, D i) → ℂ) (a T x : ℝ) (ha : 0 ≤ a) (ht : a ≤ T)
    (hn : ∑ j, V j ≠ 0)
    (single : ∀ j, V j ≠ 0 → a * (log (P.value D (V j)) / log 2) ≤ x) :
    a * (log (P.value D (∑ j, V j)) / log 2) ≤ x + T * (log (Fintype.card J) / log 2) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => P.value D (V i)) Finset.univ_nonempty
  have hp := zero_lt_one.trans_le (ordinary_one_le _ hn (P.value D) (P.value (fun _ => Unit))
    (P.mono _ _) P.unit)
  have hle : P.value D (∑ i, V i) ≤ (Fintype.card J : ℝ) * P.value D (V j) := by
    refine (spectral_sum_le V (P.value D) (P.value (fun i => J × D i))
      (P.mono _ _) (P.add D J)).trans ?_
    simpa using Finset.sum_le_sum hj
  have hpos : 0 < P.value D (V j) :=
    pos_of_mul_pos_right (hp.trans_le hle) (by positivity)
  have hne : V j ≠ 0 := by
    intro e
    rw [e, P.zero] at hpos
    exact lt_irrefl _ hpos
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hl := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.log_le_log hp hle) h2.le) ha
  rw [Real.log_mul (by linarith) hpos.ne', add_div, mul_add] at hl
  linarith only [hl, single j hne,
    mul_le_mul_of_nonneg_right ht (div_nonneg (Real.log_nonneg hc) h2.le)]

end Q484.Spectral
