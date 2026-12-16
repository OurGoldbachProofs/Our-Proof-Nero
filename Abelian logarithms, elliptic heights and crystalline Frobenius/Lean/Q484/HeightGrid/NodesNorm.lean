import Q484.Readout.PowerDisc
namespace Q484.HeightGrid
open NumberField Module Q484.Readout
open scoped NumberField

theorem node_norm_bound {F S : Type} [Field F] [NumberField F] [Fintype S]
    (T : S → F) (hT : ∃ j, T j ≠ 0) (n : ℕ) (hn : 0 < n)
    (hclear : (n : F) ∈ shiftIdeal 0 T) :
    Real.logb 2 (FractionalIdeal.absNorm (shiftFraction 0 T hT) : ℝ) /
      (finrank ℚ F : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hle : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F) ≤
        shiftFraction 0 T hT := by
      change Submodule.span (𝓞 F) {(n : F)} ≤ shiftIdeal 0 T
      rw [Submodule.span_singleton_le_iff_mem]
      exact hclear
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnorm := fractional_absNorm_antitone
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hnF) hle
    rw [show (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) by simp,
      ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hnorm
    have hpos : 0 < (FractionalIdeal.absNorm (shiftFraction 0 T hT) : ℝ) := by
      exact_mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne
        (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp (shiftFraction_ne 0 T hT)))
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hpos
      (show (FractionalIdeal.absNorm (shiftFraction 0 T hT) : ℝ) ≤
        (n : ℝ) ^ finrank ℚ F by exact_mod_cast hnorm)
    rw [Real.logb_pow] at hlog

    have hd : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
    apply (div_le_iff₀ hd).mpr
    rwa [mul_comm]

end Q484.HeightGrid
