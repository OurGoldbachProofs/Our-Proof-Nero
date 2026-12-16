import Mathlib

namespace Q484.Smooth

/- Rounding in the original bases, lines 533–537.  The supplied embedding
chooses the sign of the square root of -1. -/

private theorem gaussianFloorError (z : ℂ) :
    ‖z - ((⌊z.re⌋ : ℂ) + (⌊z.im⌋ : ℂ) * Complex.I)‖ ≤ 2 := by
  have h (x : ℝ) : |x - (⌊x⌋ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
    Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  linarith [h z.re, h z.im]

variable {F : Type*} [Field F]

theorem gaussianDyadicRound (σ : F →+* ℂ) (i : F) (hi : σ i = Complex.I)
    (bits : ℕ) (z : ℂ) :
    ∃ w : F, (∃ a b : ℤ, (2 : F) ^ bits * w = (a : F) + (b : F) * i) ∧
      ‖z - σ w‖ ≤ 2 / (2 : ℝ) ^ bits := by
  have htwo : (2 : F) ≠ 0 := by
    intro e
    have he := congrArg σ e
    rw [map_ofNat, map_zero] at he
    exact (two_ne_zero : (2 : ℂ) ≠ 0) he
  let y := (2 : ℂ) ^ bits * z
  let w : F := ((⌊y.re⌋ : F) + (⌊y.im⌋ : F) * i) / (2 : F) ^ bits
  have hw : (2 : F) ^ bits * w = (⌊y.re⌋ : F) + (⌊y.im⌋ : F) * i :=
    mul_div_cancel₀ _ (pow_ne_zero bits htwo)
  refine ⟨w, ⟨_, _, hw⟩, ?_⟩
  have he := congrArg σ hw
  simp only [map_mul, map_pow, map_ofNat, map_add, map_intCast, hi] at he
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ bits)).mpr
  have hn : ‖(2 : ℂ) ^ bits‖ = (2 : ℝ) ^ bits := by
    rw [norm_pow]
    norm_num
  rw [mul_comm, ← hn, ← norm_mul, mul_sub, he]
  exact gaussianFloorError y

theorem gaussianDyadicRoundFamily {ι : Type*} (σ : F →+* ℂ) (i : F)
    (hi : σ i = Complex.I) (bits : ℕ) (z : ι → ℂ) :
    ∃ (w : ι → F) (a b : ι → ℤ), ∀ j,
      (2 : F) ^ bits * w j = (a j : F) + (b j : F) * i ∧
      ‖z j - σ (w j)‖ ≤ 2 / (2 : ℝ) ^ bits := by
  choose w hd herr using fun j => gaussianDyadicRound σ i hi bits (z j)
  choose a b hab using hd
  exact ⟨w, a, b, fun j => ⟨hab j, herr j⟩⟩

end Q484.Smooth
