import Mathlib

namespace Q473Plus.Volume

/-- The two intersection formulas in Stacks 0BEL separate multiplicity
of a top component from the degree of its reduced map. -/
theorem boundary_intersection {C : Type*} (marked : Finset C)
    (e degree : C → ℕ) (intersection : C → ℝ) {total base : ℝ}
    (components : total = ∑ c ∈ marked, (e c : ℝ) * intersection c)
    (projection : ∀ c ∈ marked, intersection c = degree c * base) :
    total = (↑(∑ c ∈ marked, e c * degree c : ℕ) : ℝ) * base := by
  rw [components, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro c hc
  rw [projection c hc, Nat.cast_mul, mul_assoc]

/-- The generic multiplicities in the component formula are lengths
of the nonreduced boundary in the local DVRs. -/
theorem boundary_intersection_from_lengths {C : Type*} (marked : Finset C)
    (R : C → Type*) [∀ c, CommRing (R c)] [∀ c, IsDomain (R c)]
    [∀ c, IsDiscreteValuationRing (R c)]
    (boundary : ∀ c, Ideal (R c))
    (e degree : C → ℕ) (intersection : C → ℝ) {total base : ℝ}
    (localEq : ∀ c ∈ marked, boundary c = IsLocalRing.maximalIdeal (R c) ^ e c)
    (components : total = ∑ c ∈ marked,
      ((Module.length (R c) (R c ⧸ boundary c)).toNat : ℝ) * intersection c)
    (projection : ∀ c ∈ marked, intersection c = degree c * base) :
    total = (↑(∑ c ∈ marked, e c * degree c : ℕ) : ℝ) * base := by
  refine boundary_intersection marked e degree intersection ?_ projection
  rw [components]
  refine Finset.sum_congr rfl ?_
  intro c hc
  rw [localEq c hc, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.toNat_natCast]

/-- The boundary has dimension r and the tower has dimension r+1.
Dividing the sum of m equal bounds by the volume denominator removes
one power of m. -/
theorem normalize_hilbert {r : ℕ} {m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (factor base rank : ℝ) (coeff : Fin r → ℝ) {sections : ℝ}
    (poly : sections = base * rank * m ^ r +
      ∑ j : Fin r, coeff j * m ^ (r - (j.val + 1))) :
    factor / (d * m ^ (r+1)) * m * sections =
      factor * base * (rank / d) +
        ∑ j : Fin r, (factor * coeff j / d) * m⁻¹ ^ (j.val + 1) := by
  rw [poly, mul_add, Finset.mul_sum]
  congr 1
  · rw [pow_succ]
    field_simp
  · refine Finset.sum_congr rfl ?_
    intro j _
    have hpow : m ^ r = m ^ (r - (j.val + 1)) * m ^ (j.val + 1) := by
      rw [← pow_add, Nat.sub_add_cancel j.isLt]
    rw [pow_succ, hpow, inv_pow]
    field_simp

end Q473Plus.Volume
