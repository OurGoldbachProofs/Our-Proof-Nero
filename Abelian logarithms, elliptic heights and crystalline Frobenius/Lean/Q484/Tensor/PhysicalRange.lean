import Q484.Scales.Dyadic
import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget
import Q484.Smooth.DigitWord
import Q484.Smooth.WaveTransfer

namespace Q484.Tensor
open Filter Q484.Scales Q484.Smooth

variable {m D : ℕ → ℕ} {k : ℕ}

/-- Lines 515–525. The Fourier frequency is below the modulus. The
individual factors of the signed digit word obey the shift bound. -/
theorem physical_wave_range (h : PaperScale m D) (hk : 0 < k) :
    ∀ᶠ i in atTop, ∀ (b : ℕ) (t : Fin (b * gridS k (m i)) × Bool) (u : ℤ),
      |u| ≤ (2 : ℤ)^waveBit t * ⌊gridY (m i)^3/2⌋₊ →
      u.natAbs < m i ^ k ∧
      ∃ d : Fin k → ℤ, (∀ j, (d j).natAbs < m i) ∧
        (∀ j l, (digitFactor (m i) (d j) j l).natAbs ≤ m i) ∧
        u = ∑ j, ∏ l, digitFactor (m i) (d j) j l := by
  filter_upwards [h.grid_dyadic hk, h.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hc hm hr
  change 1 ≤ smoothR (m i) at hr
  intro b t u hu
  have ht : waveBit t < gridS k (m i) :=
    ((finProdFinEquiv (m := b) (n := gridS k (m i))).symm t.1).2.isLt
  rw [gridY_cube, ← Int.natCast_natAbs] at hu
  have hn : u.natAbs ≤ 2^waveBit t * ⌊smoothR (m i)/2⌋₊ := by exact_mod_cast hu
  have hr0 := smoothR_pos (m i)
  have hf : (⌊smoothR (m i)/2⌋₊ : ℝ) ≤ smoothR (m i)^20 := by
    refine (Nat.floor_le (by positivity)).trans ?_
    have hh := pow_le_pow_right₀ hr (show 1 ≤ (20 : ℕ) by decide)
    rw [pow_one] at hh
    linarith
  have hx : (u.natAbs : ℝ) < (m i:ℝ)^k := by
    calc
      _ ≤ (2:ℝ)^waveBit t * (⌊smoothR (m i)/2⌋₊ : ℝ) := by exact_mod_cast hn
      _ ≤ (2:ℝ)^waveBit t * smoothR (m i)^20 :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ < (2:ℝ)^gridS k (m i) * smoothR (m i)^20 :=
        mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) ht) (by positivity)
      _ ≤ _ := hc.2
  have hu' : u.natAbs < m i ^ k := by exact_mod_cast hx
  exact ⟨hu', digitWord hm u hu'⟩

/-- Powered grid with no extra letters, word length at most U+1,
and per-letter degree at most the rounded precision scale. -/
theorem physical_grid_range (h : PaperScale m D) (k : ℕ) (a c : ℝ) :
    ∀ᶠ i in atTop, ∀ b s d : ℕ, b*s+1 ≤ auxU k (m i) →
      d ≤ ⌈precision a (m i) (D i) * smoothR (m i)^c⌉₊ →
      auxU k (m i)^100 * ((0+1)*((b*s+2)*d)) + 1 ≤ m i^6 ∧
      auxU k (m i)^100 * ((0+1)*((b*s+2)*d)) + 1 ≤ m i^D i := by
  filter_upwards [h.absorb k 1 ((100:ℕ):ℝ) 0 (show (0:ℝ) < 1 by norm_num),
    (h.D_m 1 (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num),
    h.precision_square a c, h.m_top.eventually (eventually_ge_atTop 2),
    h.D_top.eventually (eventually_ge_atTop 6)] with i hu hd hp hm hD
  simp only [Real.rpow_natCast, Real.rpow_zero, Real.rpow_one, one_mul, mul_one] at hu
  simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, one_mul] at hd
  have ht : auxU k (m i)^100 ≤ m i := by exact_mod_cast hu.trans hd
  intro b s d hbs hdeg
  have hw : b*s+2 ≤ m i^2 := by
    have hpos : 1 ≤ auxU k (m i) := by omega
    have hl := Nat.pow_le_pow_right hpos (show 1 ≤ (100:ℕ) by decide)
    rw [pow_one] at hl
    exact grid_degree_succ (e := 1) hm (by rw [pow_one]; omega)
  have hdeg' : d ≤ m i^2 := hdeg.trans (Nat.ceil_le.mpr (by simpa using hp))
  have hg : auxU k (m i)^100 * ((0+1)*((b*s+2)*d)) + 1 ≤ m i^6 := by
    rw [zero_add, one_mul]
    apply grid_degree_succ (e := 5) hm
    have he : m i^5 = m i * (m i^2 * m i^2) := by ring
    rw [he]
    exact Nat.mul_le_mul ht (Nat.mul_le_mul hw hdeg')
  exact ⟨hg, hg.trans (Nat.pow_le_pow_right (by omega) hD)⟩

end Q484.Tensor
