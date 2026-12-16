import Q484.Smooth.Dyadic
import Q484.Smooth.Convolve

namespace Q484.Smooth

/- Line 524. At either discontinuity the half-open convention agrees
   exactly with the digit of the integer quotient. -/
theorem halfDigit {t : ℝ} {q : ℕ} (hl : (q : ℝ) ≤ 2*t)
    (hu : 2*t < (q : ℝ) + 1) :
    Int.fract t < 1/2 ↔ q % 2 = 0 := by
  have h₁ : 2 * (↑(q / 2) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 2 * (q / 2) ≤ q by omega)
  have h₂ : (q : ℝ) + 1 ≤ 2 * (↑(q / 2) : ℝ) + 2 := by
    exact_mod_cast (show q + 1 ≤ 2 * (q / 2) + 2 by omega)
  have hf : ⌊t⌋ = ((q / 2 : ℕ) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_natCast]
    constructor <;> linarith
  unfold Int.fract
  rw [hf]
  simp only [Int.cast_natCast]
  constructor
  · intro ht
    by_contra h
    have he : (q : ℝ) = 2 * (↑(q / 2) : ℝ) + 1 := by
      exact_mod_cast (show q = 2 * (q / 2) + 1 by omega)
    linarith
  · intro h
    have he : (q : ℝ) = 2 * (↑(q / 2) : ℝ) := by
      exact_mod_cast (show q = 2 * (q / 2) by omega)
    linarith

theorem dyadicHalfRead {N s j : ℕ} (x : Fin (2^s) × Fin (N / 2^s))
    (hj : j + 1 ≤ s) (b : Bool) :
    halfIndicator b ((2 : ℝ)^j * ((dyadicEmbedding N s x).val / (N : ℝ))) =
      if (x.1.val / 2^(s-(j+1))) % 2 = 0 then (if b then 0 else 1)
      else (if b then 1 else 0) := by
  have hn : 0 < N := by
    have := x.2.isLt
    have := Nat.div_le_self N (2^s)
    omega
  have hr : (0 : ℝ) < N := by exact_mod_cast hn
  let m := (dyadicEmbedding N s x).val * 2^(j+1)
  have he : 2 * ((2 : ℝ)^j * ((dyadicEmbedding N s x).val / (N : ℝ))) =
      (m : ℝ) / N := by
    unfold m
    push_cast
    rw [pow_succ]
    ring
  have hl : (↑(m / N) : ℝ) ≤ (m : ℝ) / N := by
    apply (le_div_iff₀ hr).mpr
    exact_mod_cast Nat.div_mul_le_self m N
  have hu : (m : ℝ) / N < (↑(m / N) : ℝ) + 1 := by
    apply (div_lt_iff₀ hr).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (m / N)))
  rw [← he] at hl hu
  unfold halfIndicator
  have hd := halfDigit hl hu
  unfold m at hd
  rw [dyadicRead x hj] at hd
  simp only [hd]

end Q484.Smooth
