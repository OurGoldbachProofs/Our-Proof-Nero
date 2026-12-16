import Mathlib

namespace Q484.Crystal
open IsPurelyInseparable

set_option maxHeartbeats 800000 in
/-- The penultimate Frobenius preimage of the separable closure is a
proper subfield containing both the base and all p-th powers. -/
theorem frob_factor (M L : Type*) [Field M] [Field L] [Algebra M L] [Module.Finite M L]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    (hdeg : Module.finrank (frobenius L p).fieldRange L = p)
    (h : ¬ Algebra.IsSeparable M L) (x : M) :
    ∃ y : L, y ^ p = algebraMap M L x := by
  let C := separableClosure M L
  have hc : CharP C p := by
    constructor
    intro m
    rw [← (algebraMap C L).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff L p]
  have hf : FiniteDimensional C L := FiniteDimensional.right M C L
  have hpos : 0 < exponent C L := by
    by_contra! he
    apply h
    apply (separableClosure.eq_top_iff M L).mp
    apply top_unique
    intro z _
    obtain ⟨a, ha⟩ := exponent_def' C p z
    rw [Nat.eq_zero_of_le_zero he, pow_zero, pow_one] at ha
    exact ha ▸ a.property
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  change exponent C L = n + 1 at hn
  let P := (frobenius L p).fieldRange
  let U := C.toSubfield.comap (iterateFrobenius L p n)
  have hu (z : L) : z ∈ U ↔ z ^ p ^ n ∈ C := by
    change iterateFrobenius L p n z ∈ C ↔ _
    rw [iterateFrobenius_def]
  have inc : ∀ a : P, algebraMap P L a ∈ U := by
    intro a
    apply (hu _).mpr
    obtain ⟨b, hb⟩ := a.property
    change b ^ p = (a : L) at hb
    change (a : L) ^ p ^ n ∈ C
    rw [← hb, ← pow_mul, ← pow_succ', ← hn]
    obtain ⟨c, hc'⟩ := exponent_def' C p b
    rw [← hc']
    exact c.property
  let V : IntermediateField P L := U.toIntermediateField inc
  have hs := IntermediateField.isSimpleOrder_of_finrank_prime P L
    (show Nat.Prime (Module.finrank P L) by rw [show Module.finrank P L = p from hdeg]; exact Fact.out)
  rcases hs.eq_bot_or_eq_top V with hb | ht
  · have hm : algebraMap M L x ∈ V := by
      change algebraMap M L x ∈ U
      apply (hu _).mpr
      rw [← map_pow]
      exact C.algebraMap_mem (x ^ p ^ n)
    rw [hb, IntermediateField.mem_bot] at hm
    obtain ⟨a, ha⟩ := hm
    obtain ⟨y, hy⟩ := a.property
    change y ^ p = (a : L) at hy
    exact ⟨y, hy.trans ha⟩
  · obtain ⟨z, hz⟩ := exponent_min' p (show n < exponent C L by omega)
    have hz' : z ∈ V := by rw [ht]; exact IntermediateField.mem_top
    have hzc : z ^ p ^ n ∈ C := (hu z).mp hz'
    exact (hz ⟨⟨z ^ p ^ n, hzc⟩, rfl⟩).elim

end Q484.Crystal
