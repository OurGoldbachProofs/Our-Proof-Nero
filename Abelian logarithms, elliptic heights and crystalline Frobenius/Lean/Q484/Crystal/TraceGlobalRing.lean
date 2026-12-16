import Mathlib

namespace Q484.Crystal

variable {L U : Type*} [CommRing L] [CommRing U] [Algebra L U]

/-- Denominators in the affine coordinate ring clearing a fixed function. -/
def traceDenominatorIdeal (R : Subalgebra L U) (x : U) : Ideal R where
  carrier := {d : R | (d : U) * x ∈ R}
  zero_mem' := by
    change (0 : U) * x ∈ R
    rw [zero_mul]
    exact R.zero_mem
  add_mem' := by
    intro a b ha hb
    change ((a : U) + (b : U)) * x ∈ R
    rw [add_mul]
    exact R.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change (a : U) * (b : U) * x ∈ R
    rw [mul_assoc]
    exact R.mul_mem a.property hb

/-- A function regular at every maximal ideal lies in the affine ring. -/
theorem traceGlobalRing (R : Subalgebra L U) (x : U)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ d : R, d ∉ m ∧ (d : U) * x ∈ R) :
    x ∈ R := by
  have ht : traceDenominatorIdeal R x = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (traceDenominatorIdeal R x) hn
    obtain ⟨d, hd, hdx⟩ := h m hm
    exact hd (hle (show d ∈ traceDenominatorIdeal R x from hdx))
  have hone : (1 : R) ∈ traceDenominatorIdeal R x := by
    rw [ht]
    exact Submodule.mem_top
  change (1 : U) * x ∈ R at hone
  rwa [one_mul] at hone

end Q484.Crystal
