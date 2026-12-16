import Q484.Criterion.CommonDenominator

open NumberField
namespace Q484.Readout

variable {F J : Type} [Field F] [NumberField F] (q : ℕ) (T : J → F)

/-- Simultaneous divisibility conditions on a shift multiplier. -/
def shiftIdeal : Submodule (RingOfIntegers F) F where
  carrier := {z | ∀ j, ∃ y : RingOfIntegers F,
    z * T j = 2 ^ q * algebraMap (RingOfIntegers F) F y}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro z w hz hw j
    obtain ⟨a, ha⟩ := hz j
    obtain ⟨b, hb⟩ := hw j
    exact ⟨a+b, by rw [add_mul, ha, hb, map_add, mul_add]⟩
  smul_mem' := by
    intro c z hz j
    obtain ⟨a, ha⟩ := hz j
    refine ⟨c*a, ?_⟩
    rw [Algebra.smul_def, mul_assoc, ha, map_mul, mul_left_comm]

theorem mem_shiftIdeal (z : F) : z ∈ shiftIdeal q T ↔
    ∀ j, ∃ y : RingOfIntegers F, z * T j = 2 ^ q * algebraMap (RingOfIntegers F) F y :=
  Iff.rfl

variable [Fintype J]

theorem shiftIdeal_principal :
    ∃ a : RingOfIntegers F, a ≠ 0 ∧
      Submodule.span (RingOfIntegers F) {algebraMap (RingOfIntegers F) F a} ≤
        shiftIdeal q T := by
  obtain ⟨b, hb, h⟩ := Q484.Criterion.common_denominator T
  refine ⟨2 ^ q * b, mul_ne_zero (pow_ne_zero _ two_ne_zero) hb, ?_⟩
  rw [Submodule.span_singleton_le_iff_mem, mem_shiftIdeal]
  intro j
  obtain ⟨y, hy⟩ := h j
  exact ⟨y, by rw [map_mul, map_pow, map_ofNat, mul_assoc, hy]⟩

theorem shiftIdeal_ne_bot : shiftIdeal q T ≠ ⊥ := by
  obtain ⟨a, ha, h⟩ := shiftIdeal_principal q T
  rw [Submodule.span_singleton_le_iff_mem] at h
  intro he
  rw [he, Submodule.mem_bot] at h
  apply ha
  apply IsFractionRing.injective (RingOfIntegers F) F
  rw [map_zero, h]

end Q484.Readout
