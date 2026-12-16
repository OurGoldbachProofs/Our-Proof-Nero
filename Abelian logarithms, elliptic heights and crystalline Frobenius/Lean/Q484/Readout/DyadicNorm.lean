import Mathlib

namespace Q484.Readout
open scoped NumberField Pointwise

theorem dyadic_absNorm (F : Type*) [Field F] [NumberField F] (q : ℕ) :
    FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
      ((2 : F) ^ q)) = (2 : ℚ) ^ (q * Module.finrank ℚ F) := by
  have h : (2 : F)^q = algebraMap (𝓞 F) F (((2^q : ℕ) : 𝓞 F)) := by simp [map_ofNat]
  rw [h, ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  simp only [Nat.cast_pow, Nat.cast_ofNat, pow_mul]

theorem dyadic_mul_submodule {F : Type*} [Field F] [NumberField F] (q : ℕ)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
    ((FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((2 : F)^q) * I :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : Submodule (𝓞 F) F) =
    ((2 : 𝓞 F)^q) • (I : Submodule (𝓞 F) F) := by
  have h : (2 : F)^q = algebraMap (𝓞 F) F ((2 : 𝓞 F)^q) := by simp [map_ofNat]
  rw [h]
  ext x
  rw [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_singleton_mul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [FractionalIdeal.mem_coeToSubmodule, Algebra.smul_def, eq_comm]

end Q484.Readout

