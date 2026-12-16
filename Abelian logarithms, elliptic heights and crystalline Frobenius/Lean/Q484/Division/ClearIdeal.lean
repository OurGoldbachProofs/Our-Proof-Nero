import Mathlib

namespace Q484.Division

open scoped NumberField
open FractionalIdeal

/-- Clear a fractional ideal by a rational integer, retaining its exact norm. -/
theorem clearFractionalIdeal {F : Type} [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (hI : I ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧
      (∀ z : F, (d : F) * z ∈ (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ↔ z ∈ I) ∧
      (Ideal.absNorm J : ℝ) = (d : ℝ) ^ Module.finrank ℚ F * (FractionalIdeal.absNorm I : ℝ) := by
  let d := Ideal.absNorm (Ideal.span {(I.den : 𝓞 F)})
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    exact nonZeroDivisors.coe_ne_zero I.den
      (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))
  have hdF : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
    (show (d : 𝓞 F) ∈ Ideal.span {(I.den : 𝓞 F)} from Ideal.absNorm_mem _)
  let J := Ideal.span {a} * I.num
  have hJ : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      spanSingleton (nonZeroDivisors (𝓞 F)) (d : F) * I := by
    unfold J
    rw [coeIdeal_mul, coeIdeal_span_singleton, ← den_mul_self_eq_num',
      ← mul_assoc, ← map_mul (spanSingleton (nonZeroDivisors (𝓞 F))),
      ← map_mul, mul_comm a, ← ha, map_natCast]
  refine ⟨d, hd, J, ?_, ?_, ?_⟩
  · intro he
    rw [he, coeIdeal_bot] at hJ
    exact mul_ne_zero (spanSingleton_ne_zero_iff.mpr hdF) hI hJ.symm
  · intro z
    rw [hJ, mem_singleton_mul]
    constructor
    · rintro ⟨w, hw, he⟩
      exact (mul_left_cancel₀ hdF he).symm ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  · have hn := congrArg FractionalIdeal.absNorm hJ
    rw [coeIdeal_absNorm, map_mul FractionalIdeal.absNorm, absNorm_span_singleton, Algebra.norm_natCast,
      abs_of_nonneg (by positivity)] at hn
    exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) hn

end Q484.Division
