import Q484.Crystal.Homogeneous

namespace Q484.Crystal

open MvPolynomial

/-- Transfer a homogeneous vanishing test from a raw vector to the
projective coordinates recovered from it with one quadratic denominator.
Only the denominator at the target of the transfer needs to be nonzero. -/
theorem quadratic_transfer {σ ι F K : Type*} [Field F] [Field K] [Algebra F K]
    (D : MvPolynomial σ F) (A : ι → MvPolynomial σ F) (hD : D.IsHomogeneous 2)
    (hA : ∀ i, (A i).IsHomogeneous 2) (v w : σ → K) (m n : ι → K)
    (hv : ∀ i, aeval v (A i) = aeval v D * m i)
    (hw : ∀ i, aeval w (A i) = aeval w D * n i)
    (hne : aeval w D ≠ 0)
    (test : ∀ (k : ℕ) (q : MvPolynomial σ F), q.IsHomogeneous (2*k) →
      aeval v q = 0 → aeval w q = 0)
    (p : MvPolynomial ι F) (hp : aeval m p = 0) : aeval n p = 0 := by
  obtain ⟨k, q, hq, he⟩ := homogeneousReading (K := K) D A hD hA p
  have hz := test k q hq (by rw [he v m hv, hp, mul_zero])
  rw [he w n hw] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hne)

end Q484.Crystal
