import Mathlib

namespace Q484.Signed
open UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Exponent of a prime in an integral ideal. The value on zero is unused. -/
noncomputable def sigmaIdealCount (P I : Ideal R) : ℤ := by
  classical
  exact ((normalizedFactors I).count P : ℤ)

theorem sigmaIdealCount_mul (P I J : Ideal R) (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    sigmaIdealCount P (I * J) = sigmaIdealCount P I + sigmaIdealCount P J := by
  classical
  unfold sigmaIdealCount
  rw [normalizedFactors_mul (show I ≠ 0 from hi) (show J ≠ 0 from hj),
    Multiset.count_add, Nat.cast_add]

theorem sigmaIdealCount_prime (P T : Ideal R) [Decidable (P = T)]
    (ht : T ≠ ⊥) (hp : T.IsPrime) :
    sigmaIdealCount P T = if P = T then 1 else 0 := by
  classical
  have h : Prime T := by
    refine ⟨ht, fun hu => hp.ne_top (Ideal.isUnit_iff.mp hu), ?_⟩
    intro I J
    simp_rw [Ideal.dvd_iff_le, IsConcreteLE.le_iff]
    contrapose!
    rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩
    exact ⟨x * y, Ideal.mul_mem_mul hx hy, fun he => (hp.mem_or_mem he).elim hx' hy'⟩
  have hn : normalize T = T := associated_iff_eq.mp (normalize_associated T)
  unfold sigmaIdealCount
  rw [normalizedFactors_irreducible h.irreducible, hn]
  by_cases he : P = T
  · subst P
    simp
  · simp [he, Ne.symm he]

end Q484.Signed
