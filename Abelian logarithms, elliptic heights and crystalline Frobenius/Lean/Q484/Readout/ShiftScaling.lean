import Q484.Readout.ShiftIdeal

open NumberField
open scoped Pointwise

namespace Q484.Readout

variable {F J : Type} [Field F] [NumberField F] (q : ℕ) (T : J → F)

theorem mem_shiftIdeal_div (z : F) :
    z ∈ shiftIdeal q T ↔ z / 2 ^ q ∈ shiftIdeal 0 T := by
  rw [mem_shiftIdeal, mem_shiftIdeal]
  apply forall_congr'
  intro j
  apply exists_congr
  intro y
  rw [pow_zero, one_mul, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero q two_ne_zero),
    mul_comm (algebraMap (RingOfIntegers F) F y)]

theorem shiftIdeal_scaling :
    shiftIdeal q T = (2 ^ q : RingOfIntegers F) • shiftIdeal 0 T := by
  ext z
  rw [mem_shiftIdeal_div]
  change _ ↔ ∃ w ∈ shiftIdeal 0 T, (2 ^ q : RingOfIntegers F) • w = z
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Algebra.smul_def, map_pow, map_ofNat]
    field_simp
  · rintro ⟨w, hw, rfl⟩
    have he : (2 ^ q : RingOfIntegers F) • w / (2 : F) ^ q = w := by
      rw [Algebra.smul_def, map_pow, map_ofNat]
      field_simp
    rwa [he]

end Q484.Readout
