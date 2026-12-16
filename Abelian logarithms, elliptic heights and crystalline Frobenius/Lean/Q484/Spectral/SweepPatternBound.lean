import Q484.Spectral.PatternCost
import Q484.Spectral.SweepPatterns

namespace Q484.Spectral
open Real

variable {I J : Type} [Fintype I] [Fintype J]

theorem sweepArrangementBits (W : Finset (I → Fin 3)) (k : ℕ) (v : ℝ)
    (hne : W.Nonempty) (hk : k ≤ Fintype.card I)
    (hw : ∀ w ∈ W, correctionCount w = k) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hf : (k : ℝ) = Fintype.card I * v) :
    log (W.card : ℝ) / log 2 ≤ (Fintype.card I : ℝ) * patternEntropy v := by
  have hp : 0 < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have h := Real.log_le_log hp (sweepPatterns W k hk hw v hv.1 hv.2 hf)
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at h
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h

theorem sweepTotalArrangementBits (W : J → Finset (I → Fin 3)) (k : J → ℕ)
    (v : J → ℝ) (m : ℝ)
    (hne : ∀ j, (W j).Nonempty) (hk : ∀ j, k j ≤ Fintype.card I)
    (hw : ∀ j, ∀ w ∈ W j, correctionCount w = k j)
    (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ j, (k j : ℝ) = Fintype.card I * v j)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hs : ∑ j, v j = Fintype.card J * m) :
    log (∏ j, ((W j).card : ℝ)) / log 2 ≤
      (Fintype.card J : ℝ) * Fintype.card I * patternEntropy m := by
  have hp (j : J) (_ : j ∈ Finset.univ) : ((W j).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (hne j)).ne'
  rw [Real.log_prod hp, Finset.sum_div]
  refine (Finset.sum_le_sum fun j _ =>
    sweepArrangementBits (W j) (k j) (v j) (hne j) (hk j) (hw j) (hv j) (hf j)).trans ?_
  rw [← Finset.mul_sum, mul_comm (Fintype.card J : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (patternEntropySum v m hv hm hs) (by positivity)

/-- Each cell selects among its own arrangements before rescaling by 1/R. -/
theorem sweepPatternBound (W : J → Finset (I → Fin 3)) (k : J → ℕ)
    (v cell : J → ℝ) (m l u R M A L : ℝ)
    (hne : ∀ j, (W j).Nonempty) (hk : ∀ j, k j ≤ Fintype.card I)
    (hw : ∀ j, ∀ w ∈ W j, correctionCount w = k j)
    (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ j, (k j : ℝ) = Fintype.card I * v j)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hs : ∑ j, v j = Fintype.card J * m)
    (hr : m ≤ l+u) (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (selector : ∀ j, cell j ≤ ((Fintype.card I - k j : ℕ) : ℝ) * M +
      (k j : ℝ) * A + L * (log ((W j).card : ℝ) / log 2)) :
    ∑ j, cell j / R ≤ ((Fintype.card J : ℝ) * Fintype.card I / R) *
      (M + (l+u)*A + L*patternEntropy m) := by
  rw [← Finset.sum_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hR.le
  refine patternCost v cell m (l+u) (Fintype.card I) M A L hv hm hs hr
    (by positivity) ha hl ?_
  intro j
  have h := mul_le_mul_of_nonneg_left
    (sweepArrangementBits (W j) (k j) (v j) (hne j) (hk j) (hw j) (hv j) (hf j)) hl
  refine (selector j).trans ?_
  rw [Nat.cast_sub (hk j)]
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k j)) hM
  rw [hf j] at hn ⊢
  linarith only [h, hn]

end Q484.Spectral
