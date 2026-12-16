import Q484.Stopping.Pivot
import Q484.Stopping.PivotSize

namespace Q484.Stopping

/-- L1214. A square nonsingular pivot block and integral entries bounded by
R give an explicit bound for a basis of the entire integral kernel. -/
theorem pivotBasisBound {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {L : Submodule ℤ (Fin n ⊕ J → ℤ)}
    {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin n) J ℤ} {R : ℕ}
    (hL : ∀ x, x ∈ L ↔ A.mulVec (x ∘ Sum.inl) + B.mulVec (x ∘ Sum.inr) = 0)
    (hne : A.det ≠ 0)
    (hA : ∀ i j, (A i j).natAbs ≤ R) (hB : ∀ i j, (B i j).natAbs ≤ R) :
    ∃ b : Module.Basis J ℤ L, ∀ j k,
      |(b j : Fin n ⊕ J → ℤ) k| ≤ (n.factorial : ℤ) * (R : ℤ) ^ n * Fintype.card J := by
  have bound : |A.det| ≤ ((n.factorial * R ^ n : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast stopping_minor_size A R hA
  have num (i : Fin n) (j : J) :
      |(A.adjugate * B) i j| ≤ ((n.factorial * R ^ n : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast stopping_pivot_size A B R hA hB i j
  have eq : A * (A.adjugate * B) = A.det • B := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  suffices ∃ b : Module.Basis J ℤ L, ∀ j k,
      |(b j : Fin n ⊕ J → ℤ) k| ≤ (Fintype.card J : ℤ) * ((n.factorial * R ^ n : ℕ) : ℤ) by
    obtain ⟨b, hb⟩ := this
    refine ⟨b, fun j k => ?_⟩
    rw [mul_comm _ (Fintype.card J : ℤ)]
    simpa using hb j k
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_neg h] at bound
    refine pivotBasis hL hne (neg_pos.mpr h) (C := A.adjugate * B) ?_ bound num
    rw [neg_smul, neg_neg, eq]
  · rw [abs_of_pos h] at bound
    refine pivotBasis hL hne h (C := -(A.adjugate * B)) ?_ bound ?_
    · rw [Matrix.mul_neg, eq]
    · intro i j
      simpa using num i j

end Q484.Stopping
